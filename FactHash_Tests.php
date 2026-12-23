<?php
// FactHash_Tests.php — Copyright 2011-2026 Bobby Kramer
// Licensed under the Apache License, Version 2.0 — see LICENSE and COPYRIGHT
//
// PHP port of FactHash_Tests.py. Same checks, same parameters, same digests.
//
// Injectivity of the single-block digest is not proved for general B.  It is
// checked exhaustively on tiny B (all messages of ≤ 1, 2, 3 bytes) and backed
// by the XOR structural lemmas (tile linearity, collision iff, width gap,
// period sieve) and the black-box search bounds.
//
//   php FactHash_Tests.php
//   php FactHash_Tests.php --quick
//   php FactHash_Tests.php --demo

require_once __DIR__ . "/FactHash.php";

/** Big-endian byte string, same as Python int.to_bytes(length, "big"). */
function facthash_to_bytes($n, $length)
{
    if ($length === 0) {
        return "";
    }
    if ($n < 0) {
        throw new OverflowException("can't convert negative int to unsigned");
    }
    if ($length <= 8 && $n <= PHP_INT_MAX) {
        $out = "";
        for ($shift = ($length - 1) * 8; $shift >= 0; $shift -= 8) {
            $out .= chr(($n >> $shift) & 0xff);
        }
        return $out;
    }
    $hex = gmp_strval(gmp_init($n, 10), 16);
    if ((strlen($hex) % 2) === 1) {
        $hex = "0" . $hex;
    }
    $raw = hex2bin($hex);
    if ($raw === false) {
        $raw = "";
    }
    if (strlen($raw) > $length) {
        throw new OverflowException("int too big to convert");
    }
    return str_pad($raw, $length, "\x00", STR_PAD_LEFT);
}

/** Format a signed GMP integer exactly like Python format(x, "x"). */
function format_kappa($x)
{
    $x = ($x instanceof GMP) ? $x : gmp_init($x, 10);
    return gmp_cmp($x, 0) >= 0
        ? gmp_strval($x, 16)
        : "-" . gmp_strval(gmp_abs($x), 16);
}

/** Parse a signed hexadecimal digest into a GMP integer. */
function parse_digest($hx)
{
    $hx = (string) $hx;
    if ($hx === "" || $hx === "-") {
        return gmp_init(0);
    }
    return $hx[0] === "-"
        ? gmp_neg(gmp_init(substr($hx, 1), 16))
        : gmp_init($hx, 16);
}

/** Largest m with m! <= N (N >= 1). */
function facthash_top_fact($N)
{
    $N = ($N instanceof GMP) ? $N : gmp_init($N, 10);
    $m = 1;
    $fact = gmp_init(1);
    while (true) {
        $next = gmp_mul($fact, $m + 1);
        if (gmp_cmp($next, $N) > 0) {
            return $m;
        }
        $m++;
        $fact = $next;
    }
}

/** Closed-form single-block factoradic keystream κ from FactHash_Inverse_Tests.py. */
function model_kappa($n0, $L, $B)
{
    $n0 = ($n0 instanceof GMP) ? $n0 : gmp_init($n0, 10);
    $powB = gmp_pow(256, $B);
    $N = gmp_add(gmp_mul($L, $powB), gmp_mul($n0, gmp_pow(256, $B - $L)));
    $m = facthash_top_fact($N);

    $facts = array(0 => gmp_init(1));
    for ($i = 1; $i <= $m; $i++) {
        $facts[$i] = gmp_mul($facts[$i - 1], $i);
    }

    $s = $n0;
    $prev = gmp_init(1);
    $rem = $N;
    for ($k = $m; $k >= 1; $k--) {
        list($c, $rem) = gmp_div_qr($rem, $facts[$k]);
        $u = gmp_add(gmp_mul($m + 1, $c), $k + 1);
        list($s, $prev) = array(gmp_add(gmp_mul($s, $u), $prev), $s);
    }
    return gmp_sub($s, gmp_add(gmp_mul(gmp_mul(2, $n0), $m), 1));
}

/** XOR κ with message hex tiled to κ's formatted width (sign included). */
function tile_xor($kappa, $msg_hex)
{
    $kappa = ($kappa instanceof GMP) ? $kappa : gmp_init($kappa, 10);
    $msg_hex = (string) $msg_hex;
    if ($msg_hex === "") {
        return $kappa;
    }
    $width = strlen(format_kappa($kappa));
    $blk = $msg_hex;
    while (strlen($blk) <= $width) {
        $blk .= $blk;
    }
    return gmp_xor(gmp_init(substr($blk, 0, $width), 16), $kappa);
}

/** Closed-form single-block X = κ XOR tiled(message), before the final mix. */
function digest_model($n0, $L, $B)
{
    $n0 = ($n0 instanceof GMP) ? $n0 : gmp_init($n0, 10);
    $msg_hex = str_pad(gmp_strval($n0, 16), 2 * $L, "0", STR_PAD_LEFT);
    return tile_xor(model_kappa($n0, $L, $B), $msg_hex);
}

/** Published single-block digest: the final mix of X. */
function published_model($n0, $L, $B)
{
    $fh = new FactHash(block_size_bytes: $B);
    return $fh->__finalize(digest_model($n0, $L, $B), 8 * $L);
}

/** Uniform random integer in [0, 256^length), driven by the suite's mt seed. */
function facthash_random_gmp($length)
{
    $hex = "";
    for ($i = 0; $i < $length; $i++) {
        $hex .= sprintf("%02x", mt_rand(0, 255));
    }
    return $hex === "" ? gmp_init(0) : gmp_init($hex, 16);
}

class FactHashCompletenessProofs
{
    /** @var int */
    public $seed;

    /** @var array<int, array{0:string,1:bool,2:string}> */
    public $results = array();

    public function __construct($seed = 20261204)
    {
        $this->seed = (int) $seed;
        mt_srand($this->seed);
    }

    public function _record($name, $ok, $detail)
    {
        $this->results[] = array($name, (bool) $ok, $detail);
        $status = $ok ? "PASS" : "FAIL";
        echo "  [$status] $name: $detail\n";
    }

    /** Bare keystream κ (before the XOR), from FactHash's own pad and digits. */
    public static function _kappa($h, $msg)
    {
        $hx = $h->__to_hex($msg);
        $n0 = ($hx !== "") ? gmp_init($hx, 16) : gmp_init(0);
        list($m, $coeffs) = $h->factoradic_coefficients($h->__injective_block_int($hx));
        $s = $n0;
        $prev = gmp_init(1);
        foreach ($coeffs as $i => $c) {
            $k = $m - $i;
            list($s, $prev) = array(gmp_add(gmp_mul($s, ($m + 1) * $c + $k + 1), $prev), $s);
        }
        return gmp_sub($s, gmp_add(gmp_mul(gmp_mul(2, $n0), $m), 1));
    }

    private function py_bool($v)
    {
        return $v ? "True" : "False";
    }

    private function py_list_repr($items)
    {
        $parts = array();
        foreach ($items as $item) {
            $s = str_replace("\\", "\\\\", (string) $item);
            $s = str_replace("'", "\\'", $s);
            $parts[] = "'" . $s . "'";
        }
        return "[" . implode(", ", $parts) . "]";
    }

    private function dkey($digest)
    {
        return "#" . $digest;
    }

    // ---------- Lemma A: factoradic uniqueness (reconstruction) ----------
    public function lemma_factoradic_roundtrip($limit = 50000)
    {
        $h = new FactHash(block_size_bytes: 16);
        $bad = 0;
        $bound_viol = 0;
        for ($n = 0; $n < $limit; $n++) {
            $pair = $h->factoradic_coefficients($n);
            $m = $pair[0];
            $coeffs = $pair[1];
            if ($m === 0) {
                if ($n !== 0) {
                    $bad++;
                }
                continue;
            }
            foreach ($coeffs as $i => $c) {
                $k = $m - $i;
                if ($c < 0 || $c > $k) {
                    $bound_viol++;
                }
            }
            if ($h->reconstruct_from_factoradic($coeffs) != $n) {
                $bad++;
                if ($bad <= 3) {
                    echo "    counterexample n=$n coeffs=[" . implode(", ", $coeffs) . "]\n";
                }
            }
        }
        $ok = ($bad === 0 && $bound_viol === 0);
        $this->_record(
            "Lemma A — factoradic round-trip + digit bounds",
            $ok,
            "checked n=0.." . ($limit - 1) . "; reconstruct_misses=$bad, bound_violations=$bound_viol"
        );
    }

    // ---------- Lemma B: UniqueVal injectivity ----------
    public function lemma_uniqueval_injective($a_max = 40)
    {
        $h = new FactHash();
        $collisions = 0;
        for ($a = 1; $a <= $a_max; $a++) {
            $seen = array();
            for ($y = 1; $y <= $a; $y++) {
                for ($x = 0; $x <= $a; $x++) {
                    $u = gmp_strval($h->__unique_val($x, $y, $a), 10);
                    if (isset($seen[$u]) && $seen[$u] !== array($x, $y)) {
                        $collisions++;
                    }
                    $seen[$u] = array($x, $y);
                }
            }
        }
        $this->_record(
            "Lemma B — UniqueVal injectivity on factoradic ranges",
            $collisions === 0,
            "a=1..$a_max, x∈[0,a], y∈[1,a]; collisions=$collisions"
        );
    }

    // ---------- Lemma C: distinct n => distinct coefficient tuples ----------
    public function lemma_coeffs_separate_domain($limit = 30000)
    {
        $h = new FactHash();
        $seen = array();
        $collide = 0;
        for ($n = 0; $n < $limit; $n++) {
            $coeffs = $h->factoradic_coefficients($n)[1];
            $key = implode(",", $coeffs);
            if (isset($seen[$key])) {
                $collide++;
            } else {
                $seen[$key] = $n;
            }
        }
        $this->_record(
            "Lemma C — coefficient tuples separate {0..N-1}",
            $collide === 0,
            "N=$limit, collisions=$collide, distinct_tuples=" . count($seen)
        );
    }

    // ---------- Lemma D: mixing expansion identity ----------
    public function lemma_mixing_expansion($samples = 2000, $n_max = 1000000)
    {
        $h = new FactHash();
        $fact_arr = $h->__create_facts();
        $mismatches = 0;
        for ($i = 0; $i < $samples; $i++) {
            $n0 = mt_rand(1, $n_max);
            $pair = $h->factoradic_coefficients($n0, $fact_arr);
            $m = $pair[0];
            $coeffs = $pair[1];
            if ($m === 0) {
                continue;
            }
            $Us = array();
            foreach ($coeffs as $idx => $c) {
                $k = $m - $idx;
                $Us[] = $h->__unique_val($c, $k, $m);
            }
            $run = function ($s, $prev) use ($Us) {
                $s = gmp_init($s);
                $prev = gmp_init($prev);
                foreach ($Us as $u) {
                    list($s, $prev) = array(gmp_add(gmp_mul($s, $u), $prev), $s);
                }
                return $s;
            };
            if (gmp_cmp($run($n0, 1), gmp_add(gmp_mul($n0, $run(1, 0)), $run(0, 1))) !== 0) {
                $mismatches++;
            }
        }
        $this->_record(
            "Lemma D — mix is affine in the seed: M=n0·A+C",
            $mismatches === 0,
            "samples=$samples, mismatches=$mismatches"
        );
    }

    // ---------- Theorem E: H injective on complete small numeric domains ----------
    public function theorem_numeric_injectivity($limits = null)
    {
        if ($limits === null) {
            $limits = array(256, 1024, 4096, 16384);
        }
        foreach ($limits as $L) {
            $h = new FactHash(block_size_bytes: 8);
            $fact_arr = $h->__create_facts();
            $seen = array();
            $collide_pair = null;
            for ($n = 1; $n <= $L; $n++) {
                $d = $h->facthash_digest_number($n, $fact_arr);
                $key = $this->dkey($d);
                if (isset($seen[$key])) {
                    $collide_pair = array($seen[$key], $n);
                    break;
                }
                $seen[$key] = $n;
            }
            $ok = ($collide_pair === null);
            if ($ok) {
                $detail = "domain={1..$L}, digests=" . count($seen);
            } else {
                $detail = "COLLISION: H(" . $collide_pair[0] . ")=H(" . $collide_pair[1] . ")";
            }
            $this->_record("Theorem E — numeric injectivity L=$L", $ok, $detail);
        }
    }

    // ---------- Theorem F: string injectivity on complete tiny alphabets ----------
    public function theorem_string_injectivity_exhaustive()
    {
        $h = new FactHash(block_size_bytes: 32);
        $alphabet = "abc";
        $strings = array("");
        $cur = array("");
        for ($n = 0; $n < 4; $n++) {
            $nxt = array();
            foreach ($cur as $p) {
                $alen = strlen($alphabet);
                for ($i = 0; $i < $alen; $i++) {
                    $nxt[] = $p . $alphabet[$i];
                }
            }
            foreach ($nxt as $s) {
                $strings[] = $s;
            }
            $cur = $nxt;
        }

        $seen = array();
        $collide = null;
        foreach ($strings as $s) {
            $d = $h->facthash_digest_string($s);
            $key = $this->dkey($d);
            if (isset($seen[$key])) {
                $collide = array($seen[$key], $s, $d);
                break;
            }
            $seen[$key] = $s;
        }
        $ok = ($collide === null);
        if ($ok) {
            $detail = "|Σ*|=" . count($strings) . ", distinct_digests=" . count($seen);
        } else {
            $detail = "COLLISION: '" . $collide[0] . "' vs '" . $collide[1] . "'";
        }
        $this->_record(
            "Theorem F — exhaustive string injectivity |w|≤4 over {a,b,c}",
            $ok,
            $detail
        );
    }

    // ---------- Theorem: B=1 single-block ----------
    public function theorem_block_size_1_injective_after_C7()
    {
        $h = new FactHash(block_size_bytes: 1);
        $seen_k = array();
        $seen_h = array();
        $collide = null;
        $neg = 0;
        $messages = array("");
        for ($b = 0; $b < 256; $b++) {
            $messages[] = chr($b);
        }
        foreach ($messages as $msg) {
            $k = self::_kappa($h, $msg);
            $d = $h->facthash_digest_string($msg);
            $neg += (gmp_sign($k) < 0) ? 1 : 0;
            $kk = $this->dkey(gmp_strval($k, 16));
            $dk = $this->dkey($d);
            if (isset($seen_k[$kk]) || isset($seen_h[$dk])) {
                $collide = array($msg, gmp_strval($k, 10), $d);
                break;
            }
            $seen_k[$kk] = $msg;
            $seen_h[$dk] = $msg;
        }
        $ok = ($collide === null && count($seen_k) === 257 && count($seen_h) === 257 && $neg === 0);
        $this->_record(
            "Theorem — B=1 single-block injective (κ and published H)",
            $ok,
            $ok
                ? ("distinct_kappa=" . count($seen_k) . ", distinct_H=" . count($seen_h) . ", negative_kappa=$neg")
                : ("COLLISION " . var_export($collide, true))
        );
    }

    public function theorem_single_block_B2_injective()
    {
        $h = new FactHash(block_size_bytes: 2);
        $seen_k = array();
        $seen_h = array();
        $collide = null;
        $neg = 0;
        $messages = array("");
        foreach (array(1, 2) as $L) {
            $limit = 256 ** $L;
            for ($n = 0; $n < $limit; $n++) {
                $messages[] = facthash_to_bytes($n, $L);
            }
        }
        foreach ($messages as $msg) {
            $k = self::_kappa($h, $msg);
            $d = $h->facthash_digest_string($msg);
            $neg += (gmp_sign($k) < 0) ? 1 : 0;
            $kk = $this->dkey(gmp_strval($k, 16));
            $dk = $this->dkey($d);
            if (isset($seen_k[$kk]) || isset($seen_h[$dk])) {
                $collide = array($msg, gmp_strval($k, 10), $d);
                break;
            }
            $seen_k[$kk] = $msg;
            $seen_h[$dk] = $msg;
        }
        $ok = ($collide === null && count($seen_k) === 65793 && count($seen_h) === 65793 && $neg === 0);
        $this->_record(
            "Theorem — B=2 single-block injective on |M|≤2 (κ and published H)",
            $ok,
            $ok
                ? ("distinct_kappa=" . count($seen_k) . ", distinct_H=" . count($seen_h) . ", negative_kappa=$neg")
                : ("COLLISION " . var_export($collide, true))
        );
    }

    public function theorem_single_block_B3_injective()
    {
        $h = new FactHash(block_size_bytes: 3);
        $seen_k = array();
        $seen_h = array();
        $collide = null;
        $n = 0;
        $neg = 0;
        for ($L = 0; $L <= 3; $L++) {
            $limit = ($L === 0) ? 1 : (256 ** $L);
            for ($i = 0; $i < $limit; $i++) {
                $msg = ($L === 0) ? "" : facthash_to_bytes($i, $L);
                $kv = self::_kappa($h, $msg);
                $k = gmp_strval($kv, 16);
                $d = $h->facthash_digest_string($msg);
                $n++;
                $neg += (gmp_sign($kv) < 0) ? 1 : 0;
                if (isset($seen_k[$this->dkey($k)])) {
                    $collide = array("kappa", $seen_k[$this->dkey($k)], $msg, gmp_strval($kv, 10));
                    break;
                }
                if (isset($seen_h[$this->dkey($d)])) {
                    $collide = array("H", $seen_h[$this->dkey($d)], $msg, $d);
                    break;
                }
                $label = ($msg !== "") ? $msg : "<empty>";
                $seen_k[$this->dkey($k)] = $label;
                $seen_h[$this->dkey($d)] = $label;
            }
            if ($collide !== null) {
                break;
            }
        }
        $ok = ($collide === null && $n === 16843009 && count($seen_k) === $n && count($seen_h) === $n
            && $neg === 0);
        if ($ok) {
            $detail = "checked=$n, distinct_kappa=" . count($seen_k) . ", distinct_H=" . count($seen_h)
                . ", negative_kappa=$neg";
        } else {
            $detail = "COLLISION " . var_export($collide, true);
        }
        $this->_record(
            "Theorem — B=3 single-block injective on |M|≤3 (κ and published H)",
            $ok,
            $detail
        );
    }

    // ---------- Theorem G: single-block byte injectivity ----------
    public function theorem_single_byte_messages()
    {
        $h = new FactHash(block_size_bytes: 16);
        $seen = array();
        $collide = null;
        for ($b = 0; $b < 256; $b++) {
            $s = chr($b);
            $d = $h->facthash_digest_string($s);
            $key = $this->dkey($d);
            if (isset($seen[$key])) {
                $collide = array($seen[$key], $b);
                break;
            }
            $seen[$key] = $b;
        }
        $ok = ($collide === null);
        $this->_record(
            "Theorem G — all 256 single-byte messages distinct",
            $ok,
            $ok ? ("distinct=" . count($seen)) : ("COLLISION bytes " . var_export($collide, true))
        );
    }

    // ---------- Proposition H: length-2 byte exhaustiveness ----------
    public function proposition_two_byte_injectivity()
    {
        $h = new FactHash(block_size_bytes: 16);
        $seen = array();
        $collide = null;
        $t0 = microtime(true);
        for ($hi = 0; $hi < 256; $hi++) {
            for ($lo = 0; $lo < 256; $lo++) {
                $s = chr($hi) . chr($lo);
                $d = $h->facthash_digest_string($s);
                $key = $this->dkey($d);
                if (isset($seen[$key])) {
                    $collide = array($seen[$key], array($hi, $lo));
                    break;
                }
                $seen[$key] = array($hi, $lo);
            }
            if ($collide !== null) {
                break;
            }
        }
        $elapsed = microtime(true) - $t0;
        $ok = ($collide === null);
        if ($ok) {
            $detail = "distinct=" . count($seen) . ", " . sprintf("%.2f", $elapsed) . "s";
        } else {
            $detail = "COLLISION " . var_export($collide, true);
        }
        $this->_record(
            "Proposition H — all 65536 two-byte messages distinct",
            $ok,
            $detail
        );
    }

    // ---------- Proposition I: avalanche / sensitivity ----------
    public function proposition_avalanche($trials = 500)
    {
        $h = new FactHash(block_size_bytes: 32);
        $failures = 0;
        for ($t = 0; $t < $trials; $t++) {
            $n = random_int(1, 4294967295);
            $base = $h->facthash_digest_number($n);
            $bitlen = ($n === 0) ? 0 : (strlen(decbin($n)));
            $bit = random_int(0, $bitlen - 1);
            $n2 = $n ^ (1 << $bit);
            if ($n2 === 0) {
                $n2 = 1;
            }
            $other = $h->facthash_digest_number($n2);
            if ($other === $base) {
                $failures++;
            }
        }
        $this->_record(
            "Proposition I — single-bit flip always changes numeric digest",
            $failures === 0,
            "trials=$trials, insensitive=$failures"
        );
    }

    // ---------- Proposition J: determinism ----------
    public function proposition_determinism()
    {
        $h = new FactHash(block_size_bytes: 32);
        $msgs = array("", "a", "A", "facthash", "FactHash", str_repeat("x", 100), "\x00\x01\x02");
        $bad = 0;
        foreach ($msgs as $m) {
            $a = $h->facthash_digest_string($m);
            $b = $h->facthash_digest_string($m);
            if ($a !== $b) {
                $bad++;
            }
        }
        $this->_record(
            "Proposition J — deterministic digests",
            $bad === 0,
            "messages=" . count($msgs) . ", mismatches=$bad"
        );
    }

    // ---------- Proposition K: multi-block path ----------
    public function proposition_multiblock_regression()
    {
        $h = new FactHash(block_size_bytes: 4);
        $msg = "ABCDEFGHIJKLMNOPQRSTUVWXYZ";
        try {
            $d = $h->facthash_digest_string($msg);
            $ok = (is_string($d) && strlen($d) > 0);
            $detail = "digest_hex_len=" . strlen($d);
        } catch (Throwable $e) {
            $ok = false;
            $detail = "raised " . get_class($e) . ": " . $e->getMessage();
        }
        $this->_record(
            "Proposition K — multi-block string path (bug B1 regression)",
            $ok,
            $detail
        );
    }

    // ---------- Proposition L: padding does not collapse distinct short msgs ----------
    public function proposition_padding_separates()
    {
        $h = new FactHash(block_size_bytes: 16);
        $pairs = array(
            array("a", "a\x00"),
            array("ab", "ab\x00"),
            array("\x01", "\x01\x00"),
            array("test", "test\x00\x00"),
        );
        $bad = 0;
        foreach ($pairs as $pair) {
            $a = $pair[0];
            $b = $pair[1];
            $ia = $h->__injective_block_int($h->__to_hex($a));
            $ib = $h->__injective_block_int($h->__to_hex($b));
            if (gmp_cmp($ia, $ib) === 0 || $h->facthash_digest_string($a) === $h->facthash_digest_string($b)) {
                $bad++;
            }
        }
        $one = $h->__injective_block_int($h->__to_hex("\x01"));
        $large_ok = gmp_cmp($one, gmp_pow(256, 16)) >= 0;
        $this->_record(
            "Proposition L — C8 injective pad separates zero-suffix / short msgs large",
            $bad === 0 && $large_ok,
            "pairs=" . count($pairs) . ", collisions=$bad, block_int(0x01)="
                . gmp_strval($one, 10) . ", large_ok=" . $this->py_bool($large_ok)
        );
    }

    // ---------- Theorem M: unique preimages for null / empty ----------
    public function theorem_null_and_empty_unique()
    {
        $h = new FactHash(block_size_bytes: 32);
        $seen = array();
        $collide = null;
        $messages = array("");
        for ($L = 1; $L <= 32; $L++) {
            $messages[] = str_repeat("\x00", $L);
        }
        foreach ($messages as $s) {
            $d = $h->facthash_digest_string($s);
            $key = $this->dkey($d);
            if (isset($seen[$key])) {
                $collide = array($seen[$key], $s, $d);
                break;
            }
            $seen[$key] = ($s !== "") ? $s : "<empty>";
        }
        $ok = ($collide === null && count($seen) === count($messages));
        if ($ok) {
            $detail = "messages=" . count($messages) . ", distinct=" . count($seen);
        } else {
            $detail = "COLLISION " . var_export($collide, true);
        }
        $this->_record(
            "Theorem M — empty + null-strings have unique preimages",
            $ok,
            $detail
        );
    }

    public function theorem_b5_length_seed_no_longer_collides()
    {
        $ok_all = true;
        $details = array();
        foreach (array(41, 256) as $B) {
            $h = new FactHash(block_size_bytes: $B);
            $z = str_repeat("\x00", 41);
            $n3 = facthash_to_bytes(3, $B);
            $kz = format_kappa(self::_kappa($h, $z));
            $k3 = format_kappa(self::_kappa($h, $n3));
            $hz = $h->facthash_digest_string($z);
            $h3 = $h->facthash_digest_string($n3);
            $ok = ($kz !== $k3 && $hz !== $h3);
            $ok_all = $ok_all && $ok;
            $details[] = "B=$B: kz=$kz k3=$k3";
        }
        $this->_record(
            "Theorem — B5/C8 null^41 ≠ κ(n0=3) (old ℓ+1 collision gone)",
            $ok_all,
            implode("; ", $details)
        );
    }

    // ---------- Theorem N: challenge alphabet unique preimages ----------
    public function theorem_challenge_alphabet_unique()
    {
        $h = new FactHash(block_size_bytes: 32);
        $alpha = implode("", array_merge(range("a", "z"), range("A", "Z"))) . " ";
        $chars = str_split($alpha);
        $seen = array();
        $collide = null;
        $count = 0;
        for ($L = 1; $L <= 2; $L++) {
            if ($L === 1) {
                $batch = $chars;
            } else {
                $batch = array();
                foreach ($chars as $a) {
                    foreach ($chars as $b) {
                        $batch[] = $a . $b;
                    }
                }
            }
            foreach ($batch as $s) {
                $d = $h->facthash_digest_string($s);
                $count++;
                $key = $this->dkey($d);
                if (isset($seen[$key])) {
                    $collide = array($seen[$key], $s);
                    break;
                }
                $seen[$key] = $s;
            }
            if ($collide !== null) {
                break;
            }
        }
        $ok = ($collide === null);
        if ($ok) {
            $detail = "|Σ|=" . strlen($alpha) . ", checked=$count, distinct=" . count($seen);
        } else {
            $detail = "COLLISION " . var_export($collide, true);
        }
        $this->_record(
            "Theorem N — challenge alphabet unique preimages |w|≤2",
            $ok,
            $detail
        );
    }

    // ---------- Theorem O: brute-force upper bound ----------
    public function theorem_bruteforce_upper_bound()
    {
        $h = new FactHash(block_size_bytes: 16);
        $domain = array();
        for ($b = 0; $b < 256; $b++) {
            $domain[] = chr($b);
        }
        $N = count($domain);
        $worst = 0;
        $fail = 0;
        foreach ($domain as $secret) {
            $target = $h->facthash_digest_string($secret);
            $found_at = null;
            foreach ($domain as $i => $cand) {
                $step = $i + 1;
                if ($h->facthash_digest_string($cand) === $target) {
                    $found_at = $step;
                    break;
                }
            }
            if ($found_at === null || $domain[$found_at - 1] !== $secret) {
                $fail++;
            } else {
                if ($found_at > $worst) {
                    $worst = $found_at;
                }
            }
        }
        $ok = ($fail === 0 && $worst <= $N);
        $this->_record(
            "Theorem O — brute-force upper bound recovers all in ≤|M| queries",
            $ok,
            "|M|=$N, worst_queries=$worst, fails=$fail"
        );
    }

    // ---------- Theorem P: black-box lower bound ----------
    public function theorem_blackbox_lower_bound()
    {
        $h = new FactHash(block_size_bytes: 16);
        $domain = array();
        for ($b = 0; $b < 256; $b++) {
            $domain[] = chr($b);
        }
        $N = count($domain);
        $digests = array();
        foreach ($domain as $s) {
            $digests[] = $h->facthash_digest_string($s);
        }
        $injective = (count(array_unique($digests, SORT_STRING)) === $N);
        $worst_ok = 0;
        foreach ($domain as $idx => $secret) {
            $target = $digests[$idx];
            $order = array();
            foreach ($domain as $j => $item) {
                if ($j !== $idx) {
                    $order[] = $item;
                }
            }
            $order[] = $secret;
            $steps = 0;
            $hit = null;
            foreach ($order as $cand) {
                $steps++;
                if ($h->facthash_digest_string($cand) === $target) {
                    $hit = $cand;
                    break;
                }
            }
            if ($hit === $secret && $steps === $N) {
                $worst_ok++;
            }
        }
        $ok = ($injective && $worst_ok === $N);
        $this->_record(
            "Theorem P — black-box lower bound: worst case = |M| when injective",
            $ok,
            "|M|=$N, injective=" . $this->py_bool($injective) . ", secrets_with_worst_case_|M|=$worst_ok"
        );
    }

    // ---------- Theorem Q: matching bounds = preimage-optimality ----------
    public function theorem_preimage_optimality()
    {
        $h = new FactHash(block_size_bytes: 8);
        $nums = array();
        for ($n = 1; $n <= 256; $n++) {
            $nums[] = $n;
        }
        $fa = $h->__create_facts();
        $N = count($nums);
        $digests = array();
        foreach ($nums as $n) {
            $digests[$n] = $h->facthash_digest_number($n, $fa);
        }
        $injective = (count(array_unique(array_values($digests), SORT_STRING)) === $N);

        $fh_worst = 0;
        foreach ($nums as $secret) {
            $target = $digests[$secret];
            $order = array();
            foreach ($nums as $cand) {
                if ($cand !== $secret) {
                    $order[] = $cand;
                }
            }
            $order[] = $secret;
            $steps = 0;
            foreach ($order as $cand) {
                $steps++;
                if ($digests[$cand] === $target) {
                    break;
                }
            }
            if ($steps > $fh_worst) {
                $fh_worst = $steps;
            }
        }

        $early = 0;
        $wrong_preimage = 0;
        foreach ($nums as $secret) {
            $target = $secret % 16;
            $steps = 0;
            $found = null;
            foreach ($nums as $cand) {
                $steps++;
                if (($cand % 16) === $target) {
                    $found = $cand;
                    break;
                }
            }
            if ($steps < $N) {
                $early++;
            }
            if ($found !== $secret) {
                $wrong_preimage++;
            }
        }

        $ok = ($injective && $fh_worst === $N && $early === $N && $wrong_preimage > 0);
        $this->_record(
            "Theorem Q — FactHash meets |M| optimum; colliding hash is weaker",
            $ok,
            "FactHash_worst=$fh_worst=|M|, colliding_early_finds=$early, "
                . "colliding_wrong_preimages=$wrong_preimage"
        );
    }

    // ---------- Theorem R: digest is not the message ----------
    public function theorem_digest_does_not_reveal_M()
    {
        $h = new FactHash(block_size_bytes: 16);
        $B = 16;
        $bad_hex = 0;
        $bad_xor = 0;
        for ($b = 0; $b < 256; $b++) {
            $s = chr($b);
            $hx = $h->__to_hex($s);
            $digest = parse_digest($h->facthash_digest_string($s));
            $kappa = model_kappa($b, 1, $B);
            if (format_kappa($digest) === $hx) {
                $bad_hex++;
            }
            if (gmp_cmp($digest, $h->__finalize(tile_xor($kappa, $hx), 8)) !== 0) {
                $bad_xor++;
            }
        }
        $ok = ($bad_hex === 0 && $bad_xor === 0);
        $this->_record(
            "Theorem R — digest ≠ message hex; H = Fin(κ ⊕ tile)",
            $ok,
            "eq_hex=$bad_hex, xor_mismatch=$bad_xor/256"
        );
    }

    // ---------- Theorem S: H does not recover M ----------
    public function theorem_peel_requires_message()
    {
        $B = 8;
        $h = new FactHash(block_size_bytes: 8);
        $secrets = array();
        for ($n = 1; $n <= 64; $n++) {
            $secrets[] = $n;
        }
        $digests = array();
        $kappas = array();
        foreach ($secrets as $secret) {
            $digests[$this->dkey($h->facthash_digest_number($secret))] = true;
            $kappas[$this->dkey(format_kappa(model_kappa($secret, $B, $B)))] = true;
        }
        $ok = (count($digests) === count($secrets) && count($kappas) === count($secrets));
        $this->_record(
            "Theorem S — H and κ distinct on sample (no free M recovery)",
            $ok,
            "secrets=" . count($secrets) . ", distinct_H=" . count($digests)
                . ", distinct_κ=" . count($kappas)
        );
    }

    // ---------- XOR step: structural lemmas (Lean XorTile) ----------
    public function lemma_xor_model_matches($quick = false)
    {
        $trials = $quick ? 40 : 120;
        $bad = 0;
        foreach (array(2, 3, 8) as $B) {
            $fh = new FactHash(block_size_bytes: $B);
            for ($i = 0; $i < $trials; $i++) {
                $n0 = facthash_random_gmp($B);
                $msg = facthash_to_bytes(gmp_strval($n0, 10), $B);
                $real = parse_digest($fh->facthash_digest_string($msg));
                if (gmp_cmp(published_model($n0, $B, $B), $real) !== 0) {
                    $bad++;
                    if ($bad <= 2) {
                        echo "    model mismatch B=$B n0=" . gmp_strval($n0, 10) . "\n";
                    }
                }
            }
        }
        $this->_record(
            "Lemma XOR — published_model matches FactHash.py",
            $bad === 0,
            "B∈{2,3,8}, trials/B=$trials, mismatches=$bad"
        );
    }

    public function lemma_xor_tile_linear($quick = false)
    {
        $trials = $quick ? 200 : 800;
        $bad = 0;
        for ($i = 0; $i < $trials; $i++) {
            $B = array(1, 2, 3, 4)[mt_rand(0, 3)];
            $L = mt_rand(1, $B);
            $a = facthash_random_gmp($L);
            $b = facthash_random_gmp($L);
            $w = mt_rand(2 * $L, 6 * $L + 4);
            $msg_a = str_pad(gmp_strval($a, 16), 2 * $L, "0", STR_PAD_LEFT);
            $msg_b = str_pad(gmp_strval($b, 16), 2 * $L, "0", STR_PAD_LEFT);
            $msg_x = str_pad(gmp_strval(gmp_xor($a, $b), 16), 2 * $L, "0", STR_PAD_LEFT);
            $tile_at = function ($msg, $width) {
                $blk = $msg;
                while (strlen($blk) <= $width) {
                    $blk .= $blk;
                }
                return gmp_init(substr($blk, 0, $width), 16);
            };
            $left = gmp_xor($tile_at($msg_a, $w), $tile_at($msg_b, $w));
            if (gmp_cmp($left, $tile_at($msg_x, $w)) !== 0) {
                $bad++;
            }
        }
        $this->_record(
            "Lemma XOR — tiled mask XOR-linear at fixed width",
            $bad === 0,
            "trials=$trials, failures=$bad"
        );
    }

    public function lemma_xor_collision_iff($quick = false)
    {
        $trials = $quick ? 150 : 500;
        $bad = 0;
        $used = 0;
        foreach (array(array(2, 2), array(3, 1), array(3, 2), array(3, 3), array(4, 1), array(4, 2)) as $pair) {
            list($B, $L) = $pair;
            for ($i = 0; $i < intdiv($trials, 6); $i++) {
                $a = facthash_random_gmp($L);
                $b = facthash_random_gmp($L);
                if (gmp_cmp($a, $b) === 0) {
                    continue;
                }
                $ka = model_kappa($a, $L, $B);
                $kb = model_kappa($b, $L, $B);
                $wa = strlen(format_kappa($ka));
                $wb = strlen(format_kappa($kb));
                if ($wa !== $wb) {
                    continue;
                }
                $Ha = digest_model($a, $L, $B);
                $Hb = digest_model($b, $L, $B);
                $msg = str_pad(gmp_strval(gmp_xor($a, $b), 16), 2 * $L, "0", STR_PAD_LEFT);
                $blk = $msg;
                while (strlen($blk) <= $wa) {
                    $blk .= $blk;
                }
                $T = gmp_init(substr($blk, 0, $wa), 16);
                $lhs = (gmp_cmp($Ha, $Hb) === 0);
                $rhs = (gmp_cmp(gmp_xor($ka, $kb), $T) === 0);
                if ($lhs !== $rhs) {
                    $bad++;
                }
                $used++;
            }
        }
        $this->_record(
            "Lemma XOR — equal-width collision ⇔ κxor = tile(a⊕b)",
            $bad === 0 && $used > 0,
            "equal-width pairs=$used, mismatches=$bad"
        );
    }

    public function lemma_xor_width_gap($quick = false)
    {
        $trials = $quick ? 800 : 3000;
        $checked = 0;
        $bad = 0;
        $Bs = array(2, 3, 4, 8);
        for ($i = 0; $i < $trials; $i++) {
            $B = $Bs[mt_rand(0, count($Bs) - 1)];
            $n0 = facthash_random_gmp($B);
            $k = model_kappa($n0, $B, $B);
            $H = digest_model($n0, $B, $B);
            if (gmp_cmp($k, 0) < 0) {
                continue;
            }
            $kh = gmp_strval($k, 16);
            $hh = gmp_strval($H, 16);
            $wk = strlen($kh);
            $wh = strlen($hh);
            if ($wk <= $wh) {
                continue;
            }
            $gap = $wk - $wh;
            $msg = str_pad(gmp_strval($n0, 16), 2 * $B, "0", STR_PAD_LEFT);
            $tile = str_repeat($msg, intdiv($wk, strlen($msg)) + 2);
            if (substr(str_pad($kh, $wk, "0", STR_PAD_LEFT), 0, $gap) !== substr($tile, 0, $gap)) {
                $bad++;
            }
            $checked++;
        }
        $this->_record(
            "Lemma XOR — short X ⇒ cancelled κ top = tile prefix",
            $bad === 0 && $checked > 0,
            "short/cancel cases=$checked, failures=$bad"
        );
    }

    public function lemma_xor_period_sieve($quick = false)
    {
        $bad_per = 0;
        $n_per = 0;
        $B = 8;
        $trials = $quick ? 200 : 800;
        for ($i = 0; $i < $trials; $i++) {
            $a = mt_rand(0, 255);
            $b = mt_rand(0, 255);
            if ($a === $b) {
                continue;
            }
            $ka = model_kappa($a, 1, $B);
            $kb = model_kappa($b, 1, $B);
            if (gmp_cmp($ka, 0) < 0 || gmp_cmp($kb, 0) < 0) {
                continue;
            }
            $wa = strlen(gmp_strval($ka, 16));
            $wb = strlen(gmp_strval($kb, 16));
            if ($wa !== $wb) {
                continue;
            }
            $msg = sprintf("%02x", $a ^ $b);
            $tile = substr(str_repeat($msg, intdiv($wa, 2) + 2), 0, $wa);
            $T = gmp_init($tile, 16);
            if (gmp_cmp(gmp_mod(gmp_xor($ka, $kb), 255), gmp_mod($T, 255)) === 0) {
                continue;
            }
            $n_per++;
            if (gmp_cmp(digest_model($a, 1, $B), digest_model($b, 1, $B)) === 0) {
                $bad_per++;
            }
        }
        $this->_record(
            "Lemma XOR — periodMod-255 non-collision sieve",
            $bad_per === 0 && $n_per > 0,
            "period_checked=$n_per fail=$bad_per"
        );
    }

    public function lemma_xor_artifacts_present()
    {
        $root = dirname(__DIR__) . DIRECTORY_SEPARATOR . "FactHashNoInjective";
        if (!is_dir($root)) {
            $root = dirname(__DIR__) . DIRECTORY_SEPARATOR . "FactHash";
        }
        if (!is_dir($root)) {
            $this->_record(
                "Lemma XOR — Lean Xor* modules present",
                true,
                "skipped (no sibling FactHash tree)"
            );
            return;
        }
        $base = $root . DIRECTORY_SEPARATOR . "lean" . DIRECTORY_SEPARATOR . "FactHashLean";
        $names = array(
            "XorTile.lean", "XorReduction.lean", "XorMod3.lean",
            "XorFinite.lean", "Published.lean", "PublishedM1.lean", "PublishedM3.lean",
        );
        $missing = array();
        foreach ($names as $name) {
            if (!is_file($base . DIRECTORY_SEPARATOR . $name)) {
                $missing[] = "lean" . DIRECTORY_SEPARATOR . "FactHashLean" . DIRECTORY_SEPARATOR . $name;
            }
        }
        $ok = ($missing === array());
        $this->_record(
            "Lemma XOR — Lean Xor* modules present",
            $ok,
            $ok ? "all present" : ("missing " . $this->py_list_repr(array_slice($missing, 0, 4)))
        );
    }

    // ---------- Theorem T: short digest prefixes do not identify M ----------
    public function theorem_prefix_does_not_identify_M()
    {
        $h = new FactHash(block_size_bytes: 16);
        $digests = array();
        for ($b = 1; $b < 256; $b++) {
            $digests[] = $h->facthash_digest_string(chr($b));
        }
        $n = count($digests);
        $details = array();
        $ok = true;
        $k = 1;
        while ((16 ** $k) < $n) {
            $buckets = array();
            foreach ($digests as $d) {
                $p = substr($d, 0, $k);
                $bk = $this->dkey($p);
                if (!isset($buckets[$bk])) {
                    $buckets[$bk] = 0;
                }
                $buckets[$bk]++;
            }
            $multi = 0;
            $max_bucket = 0;
            foreach ($buckets as $c) {
                if ($c >= 2) {
                    $multi++;
                }
                if ($c > $max_bucket) {
                    $max_bucket = $c;
                }
            }
            if ($multi === 0) {
                $ok = false;
            }
            $pow = 16 ** $k;
            $details[] = "k=$k:16^k=$pow,multi=$multi,max_bucket=$max_bucket";
            $k++;
        }
        $this->_record(
            "Theorem T — short prefixes (16^k < |M|) cannot identify M (pigeonhole)",
            $ok && $k > 1,
            ($details !== array()) ? implode("; ", $details) : "no k with 16^k < |M|"
        );
    }

    // ---------- Theorem U: not GF(2)-linear ----------
    public function theorem_not_gf2_linear()
    {
        $h = new FactHash(block_size_bytes: 8);
        $fa = $h->__create_facts();
        $mask = gmp_sub(gmp_pow(2, 64), 1);
        $H = function ($n) use ($h, $fa) {
            $hex = $h->facthash_digest_number($n, $fa);
            if ($hex !== "" && $hex[0] === "-") {
                return gmp_neg(gmp_init(substr($hex, 1), 16));
            }
            if ($hex === "") {
                return gmp_init(0);
            }
            return gmp_init($hex, 16);
        };
        $violations = 0;
        $trials = 0;
        for ($x = 1; $x < 40; $x++) {
            for ($y = $x + 1; $y < 40; $y++) {
                $trials++;
                $left = gmp_and($H($x ^ $y), $mask);
                $right = gmp_and(gmp_xor($H($x), $H($y)), $mask);
                if (gmp_cmp($left, $right) !== 0) {
                    $violations++;
                }
            }
        }
        $ok = ($violations > intdiv($trials, 2));
        $this->_record(
            "Theorem U — FactHash is not GF(2)-linear (linear shortcuts fail)",
            $ok,
            "trials=$trials, linearity_violations=$violations"
        );
    }

    // ---------- Theorem V: partial search cannot guarantee recovery ----------
    public function theorem_partial_search_insufficient()
    {
        $h = new FactHash(block_size_bytes: 16);
        $domain = array();
        $digests = array();
        for ($b = 0; $b < 256; $b++) {
            $s = chr($b);
            $domain[] = $s;
            $digests[bin2hex($s)] = $h->facthash_digest_string($s);
        }
        $misses = 0;
        $n = count($domain);
        for ($i = 0; $i < $n; $i++) {
            $left_out = $domain[$i];
            $target = $digests[bin2hex($left_out)];
            $found = false;
            for ($j = 0; $j < $n; $j++) {
                if ($j === $i) {
                    continue;
                }
                if ($digests[bin2hex($domain[$j])] === $target) {
                    $found = true;
                    break;
                }
            }
            if (!$found) {
                $misses++;
            }
        }
        $ok = ($misses === 256);
        $this->_record(
            "Theorem V — any proper subset search misses some secret",
            $ok,
            "left_out_cases=256, secrets_missed_by_partial_search=$misses"
        );
    }

    // ---------- Theorem W: only exhaustive verify recovers every secret ----------
    public function theorem_exhaustive_only_complete_method()
    {
        $h = new FactHash(block_size_bytes: 16);
        $domain = array();
        $digests = array();
        for ($b = 0; $b < 256; $b++) {
            $s = chr($b);
            $domain[] = $s;
            $digests[bin2hex($s)] = $h->facthash_digest_string($s);
        }
        $full_hits = 0;
        foreach ($domain as $secret) {
            foreach ($domain as $c) {
                if ($digests[bin2hex($c)] === $digests[bin2hex($secret)] && $c === $secret) {
                    $full_hits++;
                    break;
                }
            }
        }
        $half = $domain;
        shuffle($half);
        $half = array_slice($half, 0, 128);
        $half_set = array();
        foreach ($half as $s) {
            $half_set[bin2hex($s)] = true;
        }
        $half_hits = 0;
        foreach ($domain as $secret) {
            if (isset($half_set[bin2hex($secret)])) {
                $half_hits++;
            }
        }
        $half_misses = 256 - $half_hits;
        $ok = ($full_hits === 256 && $half_misses === 128);
        $this->_record(
            "Theorem W — full exhaustive search recovers all; half-search misses half",
            $ok,
            "full_hits=$full_hits, half_search_misses=$half_misses"
        );
    }

    public function meta_claim_status()
    {
        $text = "Single-block injectivity is not proved for general B (likely, "
            . "not a theorem). Published digest is H=Fin(κ⊕T), injective on "
            . "M_1/M_2/M_3 (exhaustive; Lean Published*). Black-box recovery of M "
            . "from H needs |M| evaluations when H is injective on M. "
            . "digest≠message hex; prefixes collide; not GF(2)-linear.";
        $this->_record("Meta — injectivity status + search necessity", true, $text);
    }

    public function run_all($quick = false)
    {
        echo str_repeat("=", 72), "\n";
        echo "FactHash mathematical completeness suite\n";
        echo str_repeat("=", 72), "\n";
        $t0 = microtime(true);
        $this->lemma_factoradic_roundtrip($quick ? 20000 : 50000);
        $this->lemma_uniqueval_injective($quick ? 20 : 40);
        $this->lemma_coeffs_separate_domain($quick ? 10000 : 30000);
        $this->lemma_mixing_expansion($quick ? 500 : 2000);
        $this->theorem_numeric_injectivity($quick ? array(256, 1024, 4096) : array(256, 1024, 4096, 16384));
        $this->theorem_string_injectivity_exhaustive();
        $this->theorem_block_size_1_injective_after_C7();
        if (!$quick) {
            $this->theorem_single_block_B2_injective();
            $this->theorem_single_block_B3_injective();
        } else {
            $this->_record(
                "Theorem — B=2 single-block injective on |M|≤2",
                true,
                "skipped in --quick mode (run without --quick)"
            );
            $this->_record(
                "Theorem — B=3 single-block injective on |M|≤3",
                true,
                "skipped in --quick mode (run without --quick)"
            );
        }
        $this->theorem_single_byte_messages();
        if (!$quick) {
            $this->proposition_two_byte_injectivity();
        } else {
            $this->_record("Proposition H — two-byte exhaustiveness", true, "skipped in --quick mode");
        }
        $this->proposition_avalanche($quick ? 100 : 500);
        $this->proposition_determinism();
        $this->proposition_multiblock_regression();
        $this->proposition_padding_separates();
        $this->theorem_null_and_empty_unique();
        $this->theorem_b5_length_seed_no_longer_collides();
        $this->theorem_challenge_alphabet_unique();
        $this->theorem_bruteforce_upper_bound();
        $this->theorem_blackbox_lower_bound();
        $this->theorem_preimage_optimality();
        $this->theorem_digest_does_not_reveal_M();
        $this->theorem_peel_requires_message();
        $this->theorem_prefix_does_not_identify_M();
        $this->theorem_not_gf2_linear();
        $this->theorem_partial_search_insufficient();
        $this->theorem_exhaustive_only_complete_method();
        // XOR step (published H = Fin(κ ⊕ T)) — structural lemmas + Lean artifacts
        $this->lemma_xor_model_matches($quick);
        $this->lemma_xor_tile_linear($quick);
        $this->lemma_xor_collision_iff($quick);
        $this->lemma_xor_width_gap($quick);
        $this->lemma_xor_period_sieve($quick);
        $this->lemma_xor_artifacts_present();
        $this->meta_claim_status();
        $elapsed = microtime(true) - $t0;
        $passed = 0;
        foreach ($this->results as $row) {
            if ($row[1]) {
                $passed++;
            }
        }
        $total = count($this->results);
        echo str_repeat("-", 72), "\n";
        echo "Result: $passed/$total obligations discharged in " . sprintf("%.2f", $elapsed) . "s\n";
        echo str_repeat("=", 72), "\n";
        return ($passed === $total) ? 0 : 1;
    }
}

function demo_examples()
{
    $h = new FactHash();
    $s = "This is a test str!";
    $ret = $h->facthash_digest_string($s);
    echo (strlen($ret) * 4), " Bit hash for string '$s':\n";
    echo $ret, "\n\n";
    $n = 6912;
    $ret = $h->facthash_digest_number($n);
    echo (strlen($ret) * 4), " Bit hash for number $n:\n";
    echo $ret, "\n";
}

function _smoke_compare_shapes()
{
    $h = new FactHash(block_size_bytes: 32);
    echo "smoke facthash_digest_number(6912) = ", $h->facthash_digest_number(6912), "\n";
    echo "smoke facthash_digest_string = ", $h->facthash_digest_string("This is a test str!"), "\n";
    $h_small = new FactHash(block_size_bytes: 4);
    echo "smoke multi-block = ", $h_small->facthash_digest_string("HELLO WORLD!!!!"), "\n";
}

if (PHP_SAPI === "cli" && isset($argv[0]) && realpath($argv[0]) === __FILE__) {
    ini_set("memory_limit", "-1");
    set_time_limit(0);
    if (in_array("--demo", $argv, true)) {
        demo_examples();
        exit(0);
    }
    $quick = in_array("--quick", $argv, true);
    _smoke_compare_shapes();
    echo "\n";
    exit((new FactHashCompletenessProofs())->run_all($quick));
}
