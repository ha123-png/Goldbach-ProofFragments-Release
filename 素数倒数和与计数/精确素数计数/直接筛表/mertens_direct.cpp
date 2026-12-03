// Check the frozen reciprocal-prime lower bound using integer arithmetic.
// Usage: mertens_direct COUNTS [LOWER_EXCLUSIVE UPPER_INCLUSIVE]
// COUNTS is the little-endian output of prime_bins from count_start to
// UPPER_INCLUSIVE + 1, in steps of count_step. The optional range is for tests.

#include <primesieve.hpp>

#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>

namespace {

using u64 = std::uint64_t;
using u128 = unsigned __int128;

constexpr u64 scale = u64{1} << 60;
constexpr u64 count_start = 1048576;
constexpr u64 count_step = 8192;
constexpr u64 frozen_lower = 10000000000;
constexpr u64 frozen_upper = 1000000000000;
constexpr u64 correction_limit = 10000000;
constexpr u64 gamma_limit = 100000000;
constexpr u64 block_relative_denominator = u64{1} << 20;
constexpr u64 error_scaled = u128{2964} * scale / 1000000000;
static_assert(count_start % count_step == 0);

std::string decimal(u128 value)
{
    std::string digits;
    do {
        digits.push_back(static_cast<char>('0' + value % 10));
        value /= 10;
    } while (value != 0);
    std::reverse(digits.begin(), digits.end());
    return digits;
}

u64 parse(std::string_view arg)
{
    u64 value = 0;
    const auto end = arg.data() + arg.size();
    const auto [last, error] = std::from_chars(arg.data(), end, value);
    if (last != end || error != std::errc{})
        throw std::invalid_argument("range endpoints must be decimal integers");
    return value;
}

struct Interval {
    u128 lower;
    u128 upper;
};

// Return Q times a lower approximation to 2*atanh(z/Q) for 0 <= z <= Q/3.
u64 atanh_twice_lower(u64 z)
{
    const u64 square = u128{z} * z / scale;
    u64 power = z;
    u64 sum = 0;
    for (u64 k = 0; k < 32; ++k) {
        sum += power / (2 * k + 1);
        power = u128{power} * square / scale;
    }
    return 2 * sum;
}

Interval log_interval(u128 scaled_argument)
{
    if (scaled_argument < scale)
        throw std::invalid_argument("log_interval requires an argument of at least 1");
    static const u64 log_two_lower = atanh_twice_lower(scale / 3);
    unsigned exponent = 0;
    while (scaled_argument >= 2 * scale) {
        scaled_argument >>= 1;
        ++exponent;
    }
    const auto mantissa = static_cast<u64>(scaled_argument);
    const u64 z = u128{mantissa - scale} * scale / (mantissa + scale);
    const u128 lower = u128{exponent} * log_two_lower + atanh_twice_lower(z);

    // Binary reduction rounds the mantissa down by less than 1/Q. Since
    // d((m-1)/(m+1))/dm <= 1/2, z/Q loses less than 3/(2Q) in total.
    // The derivative of 2*atanh on [0,1/3] is at most 9/4.
    // The power recurrence loses less than 2/Q by induction: the next error
    // is bounded by the previous error / 9 plus 1/(3Q) plus 1/Q.
    // Dividing by each odd denominator loses less than another 1/Q.
    // The 32 doubled terms therefore lose less than 192/Q, and their omitted
    // tail is at most 2*(1/3)^65/(1-1/9) < 1/Q. The same bound applies to log 2
    // with z=floor(Q/3). Allow 257 units per logarithm in the decomposition.
    return {lower, lower + u64{257} * (exponent + 1)};
}

u128 gamma_upper()
{
    // Euler's constant is bounded by H_N - log N from above.
    u128 harmonic_upper = 0;
    for (u64 k = 1; k <= gamma_limit; ++k)
        harmonic_upper += scale / k + (scale % k != 0);
    const auto log_lower = log_interval(u128{gamma_limit} * scale).lower;
    if (harmonic_upper < log_lower)
        throw std::runtime_error("negative Euler constant upper bound");
    return harmonic_upper - log_lower;
}

u64 correction_lower(u64 prime)
{
    u64 lower = 0;
    u64 power = prime * prime;
    for (u64 k = 2; power <= scale / k; ++k) {
        lower += scale / (k * power);
        if (power > scale / prime)
            break;
        power *= prime;
    }
    return lower;
}

class Counts {
public:
    Counts(const std::filesystem::path& path, u64 stop)
        : input_(path, std::ios::binary)
    {
        const u64 expected_bins = (stop - count_start + count_step - 1) / count_step;
        if (!input_ || std::filesystem::file_size(path) != expected_bins * 4)
            throw std::runtime_error("count file has the wrong length for this range");
    }

    u64 next(u64 begin, u64 end)
    {
        if (position_ == available_) {
            input_.read(reinterpret_cast<char*>(buffer_.data()), buffer_.size());
            available_ = static_cast<std::size_t>(input_.gcount());
            position_ = 0;
            if (input_.bad() || available_ == 0 || available_ % 4 != 0)
                throw std::runtime_error("count file is unreadable or truncated");
        }

        u64 count = 0;
        for (unsigned byte = 0; byte < 4; ++byte)
            count |= u64{buffer_[position_++]} << (8 * byte);
        if (count > end / 2 - begin / 2)
            throw std::runtime_error("impossible prime count at " + std::to_string(begin));
        return count;
    }

private:
    std::ifstream input_;
    std::array<std::uint8_t, 65536> buffer_{};
    std::size_t position_ = 0;
    std::size_t available_ = 0;
};

struct Prefix {
    u128 reciprocal_lower = 0;
    u128 log_correction_lower = 0;
    u64 prime_count = 0;

    void add(u64 prime)
    {
        reciprocal_lower += scale / prime;
        if (prime <= correction_limit)
            log_correction_lower += correction_lower(prime);
        ++prime_count;
    }
};

Prefix check_prefix(Counts& counts, u64 split)
{
    Prefix prefix;
    primesieve::iterator primes(0, split - 1);
    auto prime = primes.next_prime();
    while (prime < count_start) {
        prefix.add(prime);
        prime = primes.next_prime();
    }
    for (u64 begin = count_start; begin < split; begin += count_step) {
        const u64 end = begin + count_step;
        const u64 expected = counts.next(begin, end);
        u64 actual = 0;
        while (prime < end) {
            prefix.add(prime);
            ++actual;
            prime = primes.next_prime();
        }
        if (actual != expected)
            throw std::runtime_error("prime count disagrees with iterator at " +
                                     std::to_string(begin));
    }
    return prefix;
}

u128 required_upper(u64 n, u128 mertens_upper)
{
    const auto log_upper = log_interval(u128{n} * scale).upper;
    const auto log_log_upper = log_interval(log_upper).upper;
    const u128 penalty_lower = u128{error_scaled} * scale / log_upper;
    return log_log_upper + mertens_upper - penalty_lower;
}

struct RangeResult {
    u128 min_margin = static_cast<u128>(-1);
    u64 first_at_min = 0;
    u64 last_at_min = 0;
    u64 blocks = 0;
};

RangeResult check_range(Counts& counts, u64 split, u64 lower_exclusive,
                        u64 upper_inclusive, u128 mertens_upper, Prefix prefix)
{
    const u64 stop = upper_inclusive + 1;
    auto sum_lower = prefix.reciprocal_lower;
    RangeResult result;
    for (u64 begin = split; begin < stop;) {
        const u64 steps = std::max<u64>(1, begin / block_relative_denominator / count_step);
        const u64 end = std::min(stop, begin + steps * count_step);
        const u64 first = std::max(begin, lower_exclusive + 1);
        const u64 last = end - 1;
        if (first <= last) {
            // The frozen right-hand threshold is increasing for n > 1.
            // Only the primes below begin enter this comparison, so the prime
            // n never contributes, even when n is the first point in a block.
            const u128 required = required_upper(last, mertens_upper);
            if (sum_lower < required) {
                throw std::runtime_error("comparison failed on [" + std::to_string(first) +
                                         "," + std::to_string(last) + "]; lower=" +
                                         decimal(sum_lower) + ", upper=" + decimal(required));
            }
            const u128 margin = sum_lower - required;
            if (margin < result.min_margin) {
                result.min_margin = margin;
                result.first_at_min = first;
                result.last_at_min = last;
            }
            ++result.blocks;
        }

        for (u64 bin_begin = begin; bin_begin < end; bin_begin += count_step) {
            const u64 bin_end = std::min(end, bin_begin + count_step);
            const u64 count = counts.next(bin_begin, bin_end);
            // Each prime in this bin has reciprocal at least 1/(bin_end - 1).
            sum_lower += u128{count} * scale / (bin_end - 1);
        }
        begin = end;
    }
    return result;
}

}  // namespace

int main(int argc, char** argv)
{
    try {
        if (argc != 2 && argc != 4)
            throw std::invalid_argument("usage: mertens_direct COUNTS [LOWER_EXCLUSIVE UPPER_INCLUSIVE]");
        const u64 lower = argc == 4 ? parse(argv[2]) : frozen_lower;
        const u64 upper = argc == 4 ? parse(argv[3]) : frozen_upper;
        const u64 split = lower / count_step * count_step;
        if (split <= correction_limit || lower >= upper || upper > frozen_upper)
            throw std::invalid_argument("range must start after the correction cutoff and end by 10^12");

        Counts counts(argv[1], upper + 1);
        const auto prefix = check_prefix(counts, split);
        const u128 gamma = gamma_upper();
        if (gamma < prefix.log_correction_lower)
            throw std::runtime_error("negative Mertens constant upper bound");
        const u128 mertens_upper = gamma - prefix.log_correction_lower;

        std::cout << "scale=" << scale << "\nrange=(" << lower << "," << upper
                  << "]\nsplit=" << split << "\nprefix_primes=" << prefix.prime_count
                  << "\nprefix_reciprocal_lower=" << decimal(prefix.reciprocal_lower)
                  << "\ngamma_upper=" << decimal(gamma)
                  << "\nlog_correction_lower=" << decimal(prefix.log_correction_lower)
                  << "\nmertens_upper=" << decimal(mertens_upper) << '\n' << std::flush;
        const auto result = check_range(counts, split, lower, upper, mertens_upper, prefix);
        std::cout << "checked_blocks=" << result.blocks
                  << "\nminimum_margin=" << decimal(result.min_margin)
                  << "\nminimum_margin_interval=[" << result.first_at_min << ","
                  << result.last_at_min << "]\nverified\n";
    } catch (const std::exception& error) {
        std::cerr << "mertens_direct: " << error.what() << '\n';
        return 1;
    }
}

