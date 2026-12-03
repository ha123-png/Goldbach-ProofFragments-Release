"""核算 7bee 原参数在一个低段整数点的增益上限。仅用本机登记源码。"""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import re


def verify(source):
    raw = source.read_bytes()
    assert sha256(raw).hexdigest() == "a9b6ce4721042bbaaa15a43fae25afb596a7b93db7b7a5eeb23522db8f294b89"
    match = re.search(rb"def ordTLit : .*? := 0x([a-fA-F0-9]+)", raw)
    assert match
    packed = int(match[1], 16)
    scale = 10**12
    lam = 798001
    upper = 0
    for _ in range(10142):
        height_word = packed & ((1 << 44) - 1)
        packed >>= 44
        denominator = (2 * lam - 1) * height_word
        upper += (scale * 8 * lam * 10**9 + denominator - 1) // denominator
    assert packed == 0
    assert upper == 17232152782431
    assert Fraction(11, 4)**12 < Fraction(798000, 4)
    assert 1100000000000 < 1050000**2
    lower = (144 * Fraction(7, 44) + Fraction(32, 100) + Fraction(10941, 10000)
             + (Fraction(1, 798000) - Fraction(6836, 10**9)) * 1050000)
    assert Fraction(upper, scale) < 18 < lower
    print(f"gain <= {upper}/{scale}; reqUpper > {lower}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="固定版本的 7bee Lean 源文件")
    verify(parser.parse_args().source)
