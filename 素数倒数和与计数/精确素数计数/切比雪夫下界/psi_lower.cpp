// Verify integer lower bounds for the Chebyshev sum from exact prime bin counts.
// Usage: psi_lower COUNTS STOP_EXCLUSIVE FIRST_INTEGER
// COUNTS has one little-endian uint32 per bin [1048576 + j*8192, b).
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;
using i128 = __int128;
constexpr u64 scale = 1ULL << 40;
constexpr u64 start = 1ULL << 20;
constexpr u64 step = 8192;
constexpr u64 max_stop = 1000000000001ULL;

// For 0 <= num/den <= 1/3, return a lower bound for
// scale * 2*atanh(num/den). Each truncation is in the downward direction.
u64 twice_atanh_lower(u64 num, u64 den) {
    const u64 z = static_cast<u128>(num) * scale / den;
    const u64 z2 = static_cast<u128>(z) * z / scale;
    u64 power = z;
    u64 total = 0;
    for (u64 odd = 1; odd < 41 && power; odd += 2) {
        total += power / odd;
        power = static_cast<u128>(power) * z2 / scale;
    }
    return 2 * total;
}

u64 log_lower(u64 x) {
    const unsigned e = 63 - __builtin_clzll(x);
    const u64 base = 1ULL << e;
    static const u64 log2 = twice_atanh_lower(1, 3);
    return e * log2 + twice_atanh_lower(x - base, x + base);
}

struct PrimePower {
    u64 value;
    u64 weight;
};

struct Initial {
    u64 count = 0;
    u128 mass = 0;
    std::vector<PrimePower> powers;
};

Initial prepare(u64 stop) {
    Initial ini;
    std::vector<bool> composite(start, false);
    for (u64 p = 2; p < start; ++p) {
        if (composite[p]) continue;
        for (u64 m = p * p; m < start; m += p) composite[m] = true;
        const u64 weight = log_lower(p);
        ++ini.count;
        ini.mass += weight;
        for (u64 pk = p * p; pk < stop; ) {
            if (pk < start) ini.mass += weight;
            else ini.powers.push_back({pk, weight});
            if (pk > (stop - 1) / p) break;
            pk *= p;
        }
    }
    // sqrt(stop-1) < start, so every exponent >= 2 has its base above listed.
    std::sort(ini.powers.begin(), ini.powers.end(),
              [](PrimePower a, PrimePower b) { return a.value < b.value; });
    return ini;
}

std::string decimal(i128 x) {
    if (x < 0) return "-" + decimal(-x);
    std::string digits;
    do {
        digits += static_cast<char>('0' + x % 10);
        x /= 10;
    } while (x);
    std::reverse(digits.begin(), digits.end());
    return digits;
}

void verify(const char *path, u64 stop, u64 first) {
    if (first < start || first >= stop || stop > max_stop)
        throw std::runtime_error("require 1048576 <= first < stop <= 1000000000001");
    std::ifstream input(path, std::ios::binary);
    if (!input) throw std::runtime_error("cannot open counts");
    Initial ini = prepare(stop);
    u128 mass = ini.mass;
    u64 prime_count = ini.count;
    std::size_t power_index = 0;
    u64 anchor = 0, anchor_log = 0, root = 0, verified = 0;
    i128 minimum = static_cast<i128>(1) << 100;
    u64 worst_a = 0, worst_b = 0;
    for (u64 a = start; a < stop; a += step) {
        const u64 b = std::min(a + step, stop);
        unsigned char bytes[4];
        if (!input.read(reinterpret_cast<char *>(bytes), 4))
            throw std::runtime_error("count file ends early at " + std::to_string(a));
        const u64 count = bytes[0] + (u64(bytes[1]) << 8) +
                          (u64(bytes[2]) << 16) + (u64(bytes[3]) << 24);
        if (count > (b - a + 1) / 2)
            throw std::runtime_error("too many prime counts at " + std::to_string(a));
        if (first < b) {
            const u64 lo = std::max(first, a);
            while ((root + 1) * (root + 1) <= lo) ++root;
            // For ALL lo <= n < b, psi(n) >= mass/scale and
            // n - .94*sqrt(n) <= b-1 - .94*floor(sqrt(lo)).
            const i128 margin = 100 * static_cast<i128>(mass) +
                94 * static_cast<i128>(scale) * root -
                100 * static_cast<i128>(scale) * (b - 1);
            if (margin < 0)
                throw std::runtime_error("bin lower bound fails [" + std::to_string(lo) +
                                         "," + std::to_string(b) + "), numerator " + decimal(margin));
            if (margin < minimum) {
                minimum = margin;
                worst_a = lo;
                worst_b = b;
            }
            verified += b - lo;
        }
        if (!anchor || a - anchor > anchor / 16384) {
            anchor = a;
            anchor_log = log_lower(anchor);
        }
        // Integral of 1/u over [anchor,a] is at least (a-anchor)/a.
        const u64 weight = anchor_log + static_cast<u128>(a - anchor) * scale / a;
        mass += static_cast<u128>(count) * weight;
        prime_count += count;
        while (power_index < ini.powers.size() && ini.powers[power_index].value < b) {
            mass += ini.powers[power_index].weight;
            ++power_index;
        }
    }
    char extra;
    if (input.get(extra) || !input.eof()) throw std::runtime_error("count file has trailing data or read error");
    if (verified != stop - first || power_index != ini.powers.size())
        throw std::runtime_error("internal coverage mismatch");
    std::cout << "FIRST=" << first << "\nSTOP_EXCLUSIVE=" << stop << "\nVERIFIED_INTEGERS=" << verified
              << "\nPRIMES_BELOW_STOP=" << prime_count << "\nMIN_MARGIN_NUM=" << decimal(minimum)
              << "\nMARGIN_DEN=" << (100 * scale) << "\nWORST_BIN=[" << worst_a << "," << worst_b << ")\n";
}

int main(int argc, char **argv) {
    try {
        if (argc != 4) throw std::runtime_error("usage: psi_lower COUNTS STOP_EXCLUSIVE FIRST_INTEGER");
        verify(argv[1], std::stoull(argv[2]), std::stoull(argv[3]));
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
