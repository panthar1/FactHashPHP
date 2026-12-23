<?php
// FactHash.php — Copyright 2011-2026 Bobby Kramer
// Licensed under the Apache License, Version 2.0 — see LICENSE and COPYRIGHT
//
// PHP port of FactHash.py. Digests match the Python reference.
// Requires the GMP extension (extension=gmp).
//
// Usage:
//   require_once 'FactHash.php';
//   $h = new FactHash();
//   echo $h->facthash_digest_string("hello");
//
// Strings are raw bytes, the same as Python str.encode("latin-1")
// for code points 0..255. ASCII text therefore hashes identically.

if (!extension_loaded("gmp")) {
    throw new RuntimeException(
        "FactHash requires the PHP gmp extension. Enable extension=gmp in php.ini."
    );
}

class FactHash
{
    /** Same default as Python BLOCK_SIZE_BYTES. */
    const BLOCK_SIZE_BYTES = 256;

    /** @var int */
    public $BLOCK_SIZE_BYTES;

    /** @var array<int, GMP>|null */
    private static $FACTS_CACHE = null;

    /** @var array<int, GMP>|null index k holds (k+1)! */
    private static $FACTS_LIST_CACHE = null;

    public function __construct($block_size_bytes = null)
    {
        $this->BLOCK_SIZE_BYTES = ($block_size_bytes === null)
            ? self::BLOCK_SIZE_BYTES
            : (int) $block_size_bytes;
    }

    // ------------------------------------------------------------------
    // Internals
    // ------------------------------------------------------------------

    private function __find_coefficient($k, $total)
    {
        // Python: total // k  (floor division, including negatives)
        return gmp_div_q($total, $k, GMP_ROUND_MINUSINF);
    }

    /** Largest m with m! <= total. Uses cached factorials when available. */
    private function __factorial_add_until_hits_total($total, $fact_list = null)
    {
        if (gmp_cmp($total, 0) <= 0) {
            return 0;
        }
        $facts = ($fact_list !== null) ? $fact_list : $this->__fact_list();
        // facts[i] == (i+1)!; find largest i with facts[i] <= total, return i+1
        $lo = 0;
        $hi = count($facts) - 1;
        $ans = 0;
        while ($lo <= $hi) {
            $mid = intdiv($lo + $hi, 2);
            if (gmp_cmp($facts[$mid], $total) <= 0) {
                $ans = $mid + 1;
                $lo = $mid + 1;
            } else {
                $hi = $mid - 1;
            }
        }
        return $ans;
    }

    public function __to_hex($s)
    {
        if ($s === null || $s === "" || $s === false) {
            return "";
        }
        if (!is_string($s)) {
            $s = (string) $s;
        }
        return bin2hex($s);
    }

    public function __create_facts()
    {
        // Max injective block int is < (B+1)*256^B; only need m! past that.
        // Grow the class cache if a later instance needs a larger B.
        $B = $this->BLOCK_SIZE_BYTES;
        $limit = gmp_mul($B + 1, gmp_pow(2, 8 * $B));

        $facts = self::$FACTS_CACHE;
        if ($facts !== null) {
            $n = count($facts);
            if (gmp_cmp($facts[$n - 1], $limit) > 0) {
                return $facts;
            }
            $i = $n + 1;
            $tmp = $facts[$n - 1];
        } else {
            $facts = array();
            $tmp = gmp_init(1);
            $i = 1;
        }
        for (;;) {
            $tmp = gmp_mul($tmp, $i);
            $facts[$i - 1] = $tmp;
            if (gmp_cmp($tmp, $limit) > 0) {
                break;
            }
            $i++;
        }
        self::$FACTS_CACHE = $facts;
        self::$FACTS_LIST_CACHE = $facts;
        return $facts;
    }

    private function __fact_list()
    {
        $this->__create_facts();
        return self::$FACTS_LIST_CACHE;
    }

    /** ((a + 1) * x) + y + 1 */
    public function __unique_val($x, $y, $a)
    {
        return gmp_add(
            gmp_add(gmp_mul(gmp_add(gmp_init($a), 1), gmp_init($x)), gmp_init($y)),
            1
        );
    }

    /**
     * Return [m, [c_m, c_{m-1}, ..., c_1]] for n >= 0 — the greedy factoradic digits.
     * $fact_arr is the factorial table from __create_facts(), or null to build it.
     */
    public function factoradic_coefficients($n, $fact_arr = null)
    {
        if ($fact_arr === null) {
            $fact_arr = $this->__create_facts();
        }
        $fact_list = $this->__fact_list();
        $ng = ($n instanceof GMP) ? $n : gmp_init($n, 10);
        if (gmp_cmp($ng, 0) <= 0) {
            return array(0, array());
        }
        $m = $this->__factorial_add_until_hits_total($ng, $fact_list);
        $coeffs = array();
        $rem = $ng;
        for ($k = $m; $k > 0; $k--) {
            $fk = $fact_arr[$k - 1];
            $c = $this->__find_coefficient($fk, $rem);
            $coeffs[] = $this->exportInteger($c);
            $rem = gmp_sub($rem, gmp_mul($fk, $c));
        }
        return array($m, $coeffs);
    }

    /** Inverse of factoradic_coefficients: sum c_k * k! with coeffs = [c_m .. c_1]. */
    public function reconstruct_from_factoradic($coeffs_high_to_low)
    {
        $m = count($coeffs_high_to_low);
        $total = gmp_init(0);
        $i = 0;
        foreach ($coeffs_high_to_low as $c) {
            $k = $m - $i;
            $fk = gmp_init(1);
            for ($j = 2; $j <= $k; $j++) {
                $fk = gmp_mul($fk, $j);
            }
            $total = gmp_add($total, gmp_mul(gmp_init($c), $fk));
            $i++;
        }
        return $this->exportInteger($total);
    }

    /** (C8) Injective block integer: N = L * 256^B + body. Returns a GMP integer. */
    public function __injective_block_int($hex_str)
    {
        $h = str_replace(array("0x", "L"), "", (string) $hex_str);
        if ((strlen($h) % 2) === 1) {
            $h = "0" . $h;
        }
        if ($h === "") {
            $raw = "";
        } else {
            $raw = hex2bin($h);
            if ($raw === false) {
                throw new InvalidArgumentException("Non-hexadecimal digit found in block");
            }
        }
        $B = (int) $this->BLOCK_SIZE_BYTES;
        if (strlen($raw) > $B) {
            $raw = substr($raw, 0, $B);
        }
        $L = strlen($raw);
        if ($L === 0) {
            $body = ($B ? ("\x80" . str_repeat("\x00", $B - 1)) : "\x80");
        } else {
            $body = $raw . str_repeat("\x00", $B - $L);
        }
        $bodyInt = ($body === "") ? gmp_init(0) : gmp_init(bin2hex($body), 16);
        $shifted = gmp_mul($L, gmp_pow(2, 8 * $B));
        return gmp_or($shifted, $bodyInt);
    }

    public function __find_coe_hex_string($n, $fact_arr)
    {
        return $this->__format_kappa($this->__block_digest($n));
    }

    /** Single-block digest as a GMP integer (format with __format_kappa later). @return GMP */
    public function __block_digest($n)
    {
        $n = str_replace(array("0x", "L"), "", (string) $n);
        $original_hex_len = strlen($n);
        $coe_mult = ($n === "") ? gmp_init(0) : gmp_init($n, 16);
        $tmp_n = $coe_mult;

        // (C8) factoradic digits from injective block int — not zero-fill pad
        $n_int = $this->__injective_block_int($n);

        $fact_list = $this->__fact_list();
        $highest_tmp_fact = $this->__factorial_add_until_hits_total($n_int, $fact_list);
        $digits = $this->__factoradic_digits($n_int, $highest_tmp_fact);

        // Python: (coe_mult, prev) = (coe_mult * unique_val(c_k, k, m) + prev, coe_mult)
        // for k = m down to 1 from prev = 1, unique_val = c_k (m + 1) + k + 1.
        // Consecutive steps compose to the matrix [[a, b], [c, d]], applied as
        // (s, p) -> (a s + b p, c s + d p) while its entries fit in an int.
        $prev = gmp_init(1);
        $place = $highest_tmp_fact;
        while ($place > 0) {
            $a = 1;
            $b = 0;
            $c = 0;
            $d = 1;
            while ($place > 0) {
                $unique = $digits[$place - 1] * ($highest_tmp_fact + 1) + $place + 1;
                if ($a > intdiv(PHP_INT_MAX - $c, $unique)
                    || $b > intdiv(PHP_INT_MAX - $d, $unique)) {
                    break;
                }
                $na = $a * $unique + $c;
                $nb = $b * $unique + $d;
                $c = $a;
                $d = $b;
                $a = $na;
                $b = $nb;
                $place--;
            }
            $s = $coe_mult;
            $coe_mult = gmp_add(gmp_mul($s, $a), gmp_mul($prev, $b));
            $prev = gmp_add(gmp_mul($s, $c), gmp_mul($prev, $d));
        }

        // (B5) m=0: kappa = -(ell+1) (signed).  m>=1: kappa = M0 - (2*n0*m + 1).
        if ($highest_tmp_fact === 0) {
            $coe_mult = gmp_neg($original_hex_len + 1);
        } else {
            $coe_mult = gmp_sub(
                $coe_mult,
                gmp_add(gmp_mul(gmp_mul(2, $tmp_n), $highest_tmp_fact), 1)
            );
        }
        if ($n === "") {
            return $coe_mult;
        }
        $width = strlen($this->__format_kappa($coe_mult));
        $tiled = str_repeat($n, intdiv($width, strlen($n)) + 1);
        return gmp_xor(gmp_init(substr($tiled, 0, $width), 16), $coe_mult);
    }

    /**
     * Factoradic digits of $n >= 0 with $m places: $digits[k - 1] is the
     * coefficient of k!.  These are the remainders of dividing by 2, 3, 4, ...,
     * the same digits Python takes greedily from the top place down.  Divisors
     * are combined while their product fits in a PHP int, so each GMP division
     * handles several places.
     * @return array<int, int>
     */
    private function __factoradic_digits($n, $m)
    {
        $digits = array();
        $place = 1;
        while ($place <= $m) {
            $divisor = $place + 1;
            $group = 1;
            while ($place + $group <= $m && $divisor <= intdiv(PHP_INT_MAX, $place + $group + 1)) {
                $divisor *= $place + $group + 1;
                $group++;
            }
            list($n, $r) = gmp_div_qr($n, $divisor);
            $remainder = gmp_intval($r);
            for ($i = 0; $i < $group; $i++) {
                $d = $place + $i + 1;
                $digits[] = $remainder % $d;
                $remainder = intdiv($remainder, $d);
            }
            $place += $group;
        }
        return $digits;
    }

    public function __format_kappa($kappa)
    {
        if (gmp_cmp($kappa, 0) >= 0) {
            return gmp_strval($kappa, 16);
        }
        return "-" . gmp_strval(gmp_abs($kappa), 16);
    }

    private function __parse_kappa($num)
    {
        $num = str_replace(array("0x", "L"), "", (string) $num);
        if ($num === "" || $num === "-") {
            return gmp_init(0);
        }
        if ($num[0] === "-") {
            return gmp_neg(gmp_init(substr($num, 1), 16));
        }
        return gmp_init($num, 16);
    }

    /** 2011 combiner: XOR kappa with the message hex tiled to kappa's hex width. */
    public function __do_xor_on_hex($num, $blk)
    {
        return $this->exportInteger($this->__xor_tiled($num, $blk));
    }

    /** @return GMP */
    private function __xor_tiled($num, $blk)
    {
        $blk = (string) $blk;
        if ($blk === "") {
            return $this->__parse_kappa($num);
        }
        $width = strlen((string) $num);
        while (strlen($blk) <= $width) {
            $blk = $blk . $blk;
        }
        return gmp_xor(gmp_init(substr($blk, 0, $width), 16), $this->__parse_kappa($num));
    }

    /**
     * PHP int when the value fits, otherwise a decimal string of the same integer.
     * @param GMP|int|string $g
     * @return int|string
     */
    private function exportInteger($g)
    {
        if (!$g instanceof GMP) {
            $g = gmp_init($g, 10);
        }
        if (gmp_cmp($g, PHP_INT_MIN) >= 0 && gmp_cmp($g, PHP_INT_MAX) <= 0) {
            return gmp_intval($g);
        }
        return gmp_strval($g, 10);
    }

    // ------------------------------------------------------------------
    // Public digests — full kappa (large integer hex), not truncated to B bytes
    // ------------------------------------------------------------------

    public function facthash_digest_number($input_num, $fact_arr = null)
    {
        if ($fact_arr === null) {
            $fact_arr = $this->__create_facts();
        }
        $number = gmp_init($input_num, 10);
        $hk = gmp_strval($number, 16);
        // A number is one block. Publish that block digest after the final mix.
        $state = $this->__finalize($this->__block_digest($hk), 4 * strlen($hk));
        return $this->__format_kappa($state);
    }

    public function facthash_digest_string($str_input)
    {
        $fact_arr = $this->__create_facts();
        $BLOCK_SIZE = $this->BLOCK_SIZE_BYTES * 2; // hex digits
        $c = $this->__to_hex($str_input);
        // (B6) Do not alias empty message to hex "00" (that is already byte 0x00).
        $bit_length = intdiv(strlen($c), 2) * 8;

        if (strlen($c) <= $BLOCK_SIZE) {
            // One block. Its block digest takes the final mix.
            $state = $this->__finalize($this->__block_digest($c), $bit_length);
        } else {
            $state = gmp_init(0);
            $first = true;
            while (strlen($c) > 0) {
                $block = substr($c, 0, $BLOCK_SIZE);
                $block_k = $this->__block_digest($block); // (B1)
                if ($first) {
                    $state = $block_k;
                    $first = false;
                } else {
                    $state = $this->__mix_fold($state, $block_k);
                }
                $c = (string) substr($c, $BLOCK_SIZE);
            }
            $state = $this->__finalize($state, $bit_length);
        }
        return $this->__format_kappa($state);
    }

    /** @return string|null Null when the file cannot be read (Python OSError -> None). */
    public function facthash_digest_file($file_input)
    {
        $BLOCK_SIZE = (int) $this->BLOCK_SIZE_BYTES;
        $state = gmp_init(0);
        $total_bytes = 0;
        $blocks = 0;
        $f = @fopen($file_input, "rb");
        if ($f === false) {
            return null;
        }
        while (true) {
            $blk = @fread($f, $BLOCK_SIZE);
            if ($blk === false) {
                fclose($f);
                return null;
            }
            if ($blk === "") {
                break; // (B4)
            }
            $block_k = $this->__block_digest($this->__to_hex($blk));
            if ($blocks === 0) {
                $state = $block_k;
            } else {
                $state = $this->__mix_fold($state, $block_k);
            }
            $blocks += 1;
            $total_bytes += strlen($blk);
        }
        fclose($f);
        // An empty file has no block, so the value stays 0. Every other file
        // takes the final mix.
        if ($blocks > 0) {
            $state = $this->__finalize($state, $total_bytes * 8);
        }
        return $this->__format_kappa($state);
    }

    /** Python `_mix_fold(state, block_k)`. */
    private function __mix_fold($state, $block_k)
    {
        $add = gmp_init('D1B54A32D192ED03', 16);
        $mixc = gmp_init('BF58476D1CE4E5B9', 16);
        $spread = gmp_init('9E3779B97F4A7C15', 16);
        $x = $block_k;
        $y = $state;
        $floor = (int) $this->BLOCK_SIZE_BYTES * 16;
        $width = max($this->__bit_length($x), $this->__bit_length($y), $floor, 1);
        $x_bit0 = gmp_and($x, 1);
        $y_bit0 = gmp_and($y, 1);
        $x_factor = gmp_or(gmp_xor(gmp_xor($x, $this->__shl($y, 2)), $mixc), 1);
        $x_factor = gmp_xor($x_factor, $this->__shl($x_bit0, 11));
        $x_factor = gmp_xor($x_factor, $this->__shl($x_bit0, 23));
        $x_factor = gmp_xor($x_factor, $this->__shl($x_bit0, 41));
        $y_factor = gmp_or(gmp_xor(gmp_xor($y, $this->__shl($x, 1)), $add), 1);
        $y_factor = gmp_xor($y_factor, $this->__shl($y_bit0, 7));
        $y_factor = gmp_xor($y_factor, $this->__shl($y_bit0, 19));
        $y_factor = gmp_xor($y_factor, $this->__shl($y_bit0, 37));
        $mixed = gmp_mul(gmp_mul(gmp_add(gmp_add($x, $y), $add), $x_factor), $y_factor);
        $mixed = gmp_xor($mixed, $this->__shr($y, 7));
        $mixed = gmp_xor($mixed, $this->__shr($x, 19));
        $mixed = gmp_xor($mixed, $this->__shr(gmp_mul($x, $spread), 3));
        $mixed = $this->__mod_mersenne($mixed, $width);
        $factor = gmp_or(gmp_xor(gmp_xor(gmp_xor($mixed, $this->__shl($x, 1)), $this->__shl($y, 3)), $add), 1);
        $folded = gmp_mul($mixed, $factor);
        $folded = gmp_xor($folded, $this->__shr($mixed, 17));
        $folded = gmp_xor($folded, $this->__shr($x, 11));
        $folded = gmp_xor($folded, $this->__shr(gmp_mul($x, $spread), 5));
        return $this->__mod_mersenne($folded, $width);
    }

    /** Same residue as value % (2^width - 1), by adding the width-bit limbs. */
    private function __mod_mersenne($value, $width)
    {
        $modulus = gmp_sub(gmp_pow(2, $width), 1);
        $negative = gmp_cmp($value, 0) < 0;
        $n = $negative ? gmp_neg($value) : $value;
        while (gmp_cmp($n, $modulus) > 0) {
            $n = gmp_add(gmp_and($n, $modulus), $this->__shr($n, $width));
        }
        if (gmp_cmp($n, $modulus) == 0) {
            $n = gmp_init(0);
        }
        if ($negative && gmp_cmp($n, 0) != 0) {
            $n = gmp_sub($modulus, $n);
        }
        return $n;
    }

    /** Python `_finalize`. Published digest, not the next chaining value. */
    public function __finalize($state, $bit_length)
    {
        $tag = gmp_init('C13FA9A902A6328F', 16);
        $block = gmp_or($this->__shl(gmp_init($bit_length), 64), $tag);
        return $this->__mix_fold($state, $block);
    }

    /** Python `<<`, including a negative value. */
    private function __shl($n, $shift)
    {
        return gmp_mul($n, gmp_pow(2, $shift));
    }

    /** Python `>>` (floor), including a negative value. */
    private function __shr($n, $shift)
    {
        if (gmp_cmp($n, 0) >= 0) {
            return gmp_div_q($n, gmp_pow(2, $shift));
        }
        $div = gmp_pow(2, $shift);
        $q = gmp_div_q(gmp_abs($n), $div);
        if (gmp_cmp(gmp_mod(gmp_abs($n), $div), 0) != 0) {
            $q = gmp_add($q, 1);
        }
        if (gmp_cmp($q, 0) == 0) {
            return gmp_init(0);
        }
        return gmp_neg($q);
    }

    private function __bit_length($n)
    {
        if (gmp_cmp($n, 0) == 0) {
            return 0;
        }
        return strlen(gmp_strval(gmp_abs($n), 2));
    }

}
