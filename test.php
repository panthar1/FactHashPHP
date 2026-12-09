<?php
// FactHash — current examples (PHP port of test.py)
// Copyright 2011-2026 Bobby Kramer
// Licensed under the Apache License, Version 2.0 — see LICENSE and COPYRIGHT
//
// Each example below is independent. Run this file to execute them:
//   php test.php
//
// Full mathematical proof suite:
//   php FactHash_Tests.php --quick
//
// Library:
//   require_once 'FactHash.php';
//   $h = new FactHash();
//   echo $h->facthash_digest_string("hello");

require_once __DIR__ . "/FactHash.php";

// ---------------------------------------------------------------------------
// 1) String digest
// ---------------------------------------------------------------------------
function example_string()
{
    $h = new FactHash();
    $msg = "This is a test str!";
    $ret = $h->facthash_digest_string($msg);
    echo "string '$msg'\n";
    echo (strlen($ret) * 4), " Bit hash returned below:\n";
    echo $ret, "\n";
}

// ---------------------------------------------------------------------------
// 2) Single number digest
// ---------------------------------------------------------------------------
function example_nums()
{
    $h = new FactHash();
    $n = 6912;
    $ret = $h->facthash_digest_number($n);
    echo "number $n\n";
    echo (strlen($ret) * 4), " Bit hash returned below:\n";
    echo $ret, "\n";
}

// ---------------------------------------------------------------------------
// 3) File digest (needs the file on disk)
// ---------------------------------------------------------------------------
function example_file()
{
    $h = new FactHash();
    $path = "README.md";
    $ret = $h->facthash_digest_file($path);
    echo "file '$path'\n";
    echo (strlen($ret) * 4), " Bit hash returned below:\n";
    echo $ret, "\n";
}

// ---------------------------------------------------------------------------
// 4) Repeated character strings: 'a', 'aa', 'aaa', ...
// ---------------------------------------------------------------------------
function example_chars()
{
    $h = new FactHash();
    $limit = 20;
    $s = "a";
    echo "chars: 'a'.. ($limit times)\n";
    for ($i = 0; $i < $limit; $i++) {
        echo $h->facthash_digest_string($s), "\n";
        $s = $s . "a";
    }
}

// ---------------------------------------------------------------------------
// 5) Consecutive numbers: 1, 2, 3, ...
// ---------------------------------------------------------------------------
function example_num_range()
{
    $h = new FactHash();
    $limit = 20;
    echo "nums: 1..$limit\n";
    for ($i = 1; $i <= $limit; $i++) {
        echo $i, " ", $h->facthash_digest_number($i), "\n";
    }
}

// ---------------------------------------------------------------------------
// Run: same examples as test.py
// ---------------------------------------------------------------------------
if (PHP_SAPI === "cli" && isset($argv[0]) && realpath($argv[0]) === __FILE__) {
    example_string();
    example_nums();
    example_file();
    example_chars();
    example_num_range();
}
