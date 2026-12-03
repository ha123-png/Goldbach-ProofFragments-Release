// Build with primesieve v12.9 sources, C++20, and -O3 -march=native.
// Both the public iterator and this program use the same mod-30 Eratosthenes
// sieve. Counting set bits in place avoids decoding each prime to an integer.
// Usage: prime_bins START STOP STEP [OUTPUT]
// Output: one little-endian uint32 per [start, min(start + step, stop)).

#include "Erat.hpp"
#include "MemoryPool.hpp"
#include "SievingPrimes.hpp"

#include <primesieve/pmath.hpp>

#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string_view>

namespace {

constexpr auto wheel_prefix_masks = [] {
    std::array<unsigned, 30> masks{};
    constexpr std::array offsets{0u, 4u, 6u, 10u, 12u, 16u, 22u, 24u};
    for (unsigned offset = 0; offset < masks.size(); ++offset) {
        for (unsigned bit = 0; bit < offsets.size(); ++bit) {
            if (offsets[bit] < offset)
                masks[offset] |= 1u << bit;
        }
    }
    return masks;
}();

uint64_t count_bits(const uint8_t* sieve, uint64_t begin, uint64_t end)
{
    const auto first = begin / 30;
    const auto last = end / 30;
    const auto first_mask = wheel_prefix_masks[begin % 30];
    const auto last_mask = wheel_prefix_masks[end % 30];

    if (first == last)
        return std::popcount(sieve[first] & (last_mask & ~first_mask));

    uint64_t count = std::popcount(static_cast<unsigned>(sieve[first]) & ~first_mask);
    auto byte = first + 1;
    for (; last - byte >= sizeof(uint64_t); byte += sizeof(uint64_t)) {
        uint64_t word;
        std::memcpy(&word, sieve + byte, sizeof(word));
        count += std::popcount(word);
    }
    for (; byte < last; ++byte)
        count += std::popcount(sieve[byte]);
    if (last_mask != 0)
        count += std::popcount(sieve[last] & last_mask);
    return count;
}

class EratSegments : private primesieve::Erat {
public:
    template <class Consumer>
    void run(uint64_t start, uint64_t stop, Consumer consume)
    {
        const auto sieve_start = std::max<uint64_t>(start, 7);
        if (sieve_start >= stop)
            return;

        constexpr uint64_t max_sieve_kib = 2048;
        primesieve::MemoryPool pool;
        primesieve::SievingPrimes sieving_primes;
        init(sieve_start, stop - 1, max_sieve_kib, pool);
        sieving_primes.init(this, max_sieve_kib, pool);
        auto prime = sieving_primes.next();

        while (hasNextSegment()) {
            // Byte zero contains candidates at segmentLow_ + {7,11,...,31}.
            // A segment owns the integers through segmentHigh_ inclusive.
            const auto begin = segmentLow_ + 7;
            const auto end = segmentHigh_ + 1;
            const auto limit = isqrt(segmentHigh_);
            while (prime <= limit) {
                addSievingPrime(prime);
                prime = sieving_primes.next();
            }
            sieveSegment();
            consume(begin, end, sieve_.data());
        }
    }
};

class BinWriter {
public:
    BinWriter(std::ostream& out, uint64_t start, uint64_t stop, uint64_t step)
        : out_(out), stop_(stop), step_(step), begin_(start), cursor_(start) {}

    void consume(uint64_t segment_begin, uint64_t segment_end, const uint8_t* sieve)
    {
        while (cursor_ < segment_end) {
            const auto bin_end = begin_ + std::min(step_, stop_ - begin_);
            const auto chunk_begin = std::max(cursor_, segment_begin);
            const auto chunk_end = std::min(bin_end, segment_end);
            if (chunk_begin < chunk_end)
                count_ += count_bits(sieve, chunk_begin - segment_begin,
                                     chunk_end - segment_begin);
            cursor_ = chunk_end;
            if (cursor_ == bin_end)
                emit();
        }
    }

    void finish()
    {
        // If the interval lies below 7, there were no wheel segments.
        while (cursor_ < stop_) {
            cursor_ = begin_ + std::min(step_, stop_ - begin_);
            emit();
        }
        out_.write(reinterpret_cast<const char*>(buffer_.data()), used_);
        out_.flush();
    }

private:
    void emit()
    {
        if (begin_ <= 5) {
            for (const auto prime : {2u, 3u, 5u})
                count_ += (begin_ <= prime && prime < cursor_);
        }
        if (count_ > std::numeric_limits<uint32_t>::max())
            throw std::runtime_error("prime count exceeds uint32; use a smaller step");

        for (unsigned shift = 0; shift < 32; shift += 8)
            buffer_[used_++] = static_cast<uint8_t>(count_ >> shift);
        if (used_ == buffer_.size()) {
            out_.write(reinterpret_cast<const char*>(buffer_.data()), used_);
            used_ = 0;
        }
        begin_ = cursor_;
        count_ = 0;
    }

    std::ostream& out_;
    const uint64_t stop_;
    const uint64_t step_;
    uint64_t begin_;
    uint64_t cursor_;
    uint64_t count_ = 0;
    std::array<uint8_t, 65536> buffer_{};
    std::size_t used_ = 0;
};

uint64_t parse(std::string_view input)
{
    uint64_t value = 0;
    const auto end = input.data() + input.size();
    const auto [position, error] = std::from_chars(input.data(), end, value);
    if (error != std::errc{} || position != end)
        throw std::invalid_argument("START, STOP and STEP must be unsigned decimal integers");
    return value;
}

}  // namespace

int main(int argc, char** argv)
{
    try {
        if (argc != 4 && argc != 5)
            throw std::invalid_argument("usage: prime_bins START STOP STEP [OUTPUT]");
        const auto start = parse(argv[1]);
        const auto stop = parse(argv[2]);
        const auto step = parse(argv[3]);
        if (stop < start || step == 0)
            throw std::invalid_argument("require START <= STOP and STEP > 0");

        std::ofstream file;
        if (argc == 5) {
            file.exceptions(std::ios::badbit | std::ios::failbit);
            file.open(argv[4], std::ios::binary);
        }
        auto& output = argc == 5 ? static_cast<std::ostream&>(file) : std::cout;
        output.exceptions(std::ios::badbit | std::ios::failbit);

        BinWriter bins(output, start, stop, step);
        EratSegments segments;
        segments.run(start, stop, [&](uint64_t begin, uint64_t end, const uint8_t* sieve) {
            bins.consume(begin, end, sieve);
        });
        bins.finish();
        if (file.is_open())
            file.close();
    } catch (const std::exception& error) {
        std::cerr << "prime_bins: " << error.what() << '\n';
        return 1;
    }
}
