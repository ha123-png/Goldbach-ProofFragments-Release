"""Check the cubic-tail count by an independent sieve and direct pair enumeration."""
import json
from math import isqrt

def prime_list(through):
    prime = bytearray(b"\1") * (through + 1)
    prime[:2] = b"\0\0"
    for value in range(2, isqrt(through) + 1):
        if prime[value]:
            for multiple in range(value * value, through + 1, value):
                prime[multiple] = 0
    return [value for value in range(2, through + 1) if prime[value]]

def main():
    x = 110_485_487_615
    assert 4798**3 < x < 4799**3
    primes = prime_list(9973)
    results = []
    for first, want_count, want_pairs in [(4861, 579, 167331), (4799, 584, 170236)]:
        tail = [value for value in primes if value >= first]
        count = len(tail)
        pairs = 0
        for i, prime in enumerate(tail):
            for larger in tail[i + 1:]:
                assert x // (prime * larger) < prime
                pairs += 1
        assert count == want_count and pairs == want_pairs == count * (count - 1) // 2
        results.append({"inclusive_prime_range":[first, 9973],"primes":count,"pairs":pairs})
    print(json.dumps({"anchor":x,"results":results},indent=2))

if __name__ == "__main__":
    main()
