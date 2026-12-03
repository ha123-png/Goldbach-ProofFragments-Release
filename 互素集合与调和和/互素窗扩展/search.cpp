#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace std;
using Clock = chrono::steady_clock;

struct Bits {
    array<uint64_t, 4> word{};
    void set(int offset) { word[offset / 64] |= uint64_t{1} << (offset % 64); }
    Bits operator|(const Bits& other) const {
        return {{{word[0] | other.word[0], word[1] | other.word[1],
                  word[2] | other.word[2], word[3] | other.word[3]}}};
    }
    int count() const {
        int total = 0;
        for (auto part : word) total += __builtin_popcountll(part);
        return total;
    }
};

struct Search {
    const int width, target;
    const Clock::time_point deadline;
    const vector<int> primes;
    vector<vector<Bits>> classes;
    vector<int> residues;
    vector<int> offsets;
    uint64_t nodes = 0, leaves = 0;

    static vector<int> small_primes(int target) {
        vector<int> result;
        for (int p = 2; 2 * p <= target; ++p) {
            bool prime = true;
            for (int divisor = 2; divisor * divisor <= p; ++divisor)
                if (p % divisor == 0) prime = false;
            if (prime) result.push_back(p);
        }
        return result;
    }

    Search(int width, int target, Clock::time_point deadline)
        : width(width), target(target), deadline(deadline), primes(small_primes(target)),
          residues(primes.size()) {
        for (int p : primes) {
            classes.emplace_back(p);
            for (int i = 0; i < width; ++i) classes.back()[i % p].set(i);
        }
    }

    static int pack(int available, const vector<int>& masks, vector<int>& memo,
                    vector<int>& choice) {
        if (memo[available] >= 0) return memo[available];
        const int bit = available & -available;
        int best = pack(available ^ bit, masks, memo, choice);
        choice[available] = bit;
        for (int mask : masks) {
            if ((mask & bit) && (mask & available) == mask) {
                const int score = 1 + pack(available ^ mask, masks, memo, choice);
                if (score > best) {
                    best = score;
                    choice[available] = mask;
                }
            }
        }
        return memo[available] = best;
    }

    bool solve_leaf() {
        ++leaves;
        const int mask_count = 1 << primes.size();
        vector<int> example(mask_count, -1), selected;
        for (int i = 0; i < width; ++i) {
            int label = 0;
            for (size_t j = 0; j < primes.size(); ++j) {
                if (i % primes[j] == residues[j]) label |= 1 << j;
            }
            if (label == 0) selected.push_back(i);
            else example[label] = i;
        }
        // A singleton can replace any intersecting selected mask at equal cardinality.
        int available = mask_count - 1;
        for (int bit = 1; bit < mask_count; bit <<= 1) {
            if (example[bit] >= 0) {
                selected.push_back(example[bit]);
                available ^= bit;
            }
        }
        if (static_cast<int>(selected.size()) < target) {
            if (static_cast<int>(selected.size()) + __builtin_popcount(available) < target)
                return false;
            vector<int> masks, memo(mask_count, -1), choice(mask_count);
            for (int mask = 1; mask < mask_count; ++mask)
                if ((mask & available) == mask && example[mask] >= 0)
                    masks.push_back(mask);
            memo[0] = 0;
            if (static_cast<int>(selected.size()) + pack(available, masks, memo, choice)
                < target) return false;
            while (available) {
                const int mask = choice[available];
                if (example[mask] >= 0) selected.push_back(example[mask]);
                available ^= mask;
            }
        }
        selected.resize(target);
        offsets = std::move(selected);
        return true;
    }

    bool search(size_t level, const Bits& marked) {
        if (++nodes % 16384 == 0 && Clock::now() >= deadline)
            throw runtime_error("search deadline reached");
        if (width - marked.count() + static_cast<int>(level) < target) return false;
        if (level == primes.size()) return solve_leaf();
        for (int r = 0; r < primes[level]; ++r) {
            residues[level] = r;
            if (search(level + 1, marked | classes[level][r])) return true;
        }
        return false;
    }
};

int main(int argc, char** argv) {
    if (argc != 6) {
        cerr << "usage: search first_width last_width first_target last_target seconds\n";
        return 2;
    }
    int first_width = atoi(argv[1]), last_width = atoi(argv[2]);
    const int first_target = atoi(argv[3]), last_target = atoi(argv[4]), seconds = atoi(argv[5]);
    if (first_width < 1 || last_width > 256 || first_width > last_width ||
        first_target < 1 || last_target > 50 || first_target > last_target || seconds < 1)
        return 2;
    const auto deadline = Clock::now() + chrono::seconds(seconds);
    for (int k = first_target; k <= last_target; ++k) {
        bool found = false;
        for (int width = first_width; width <= last_width; ++width) {
            Search candidate(width, k, deadline);
            try {
                found = candidate.search(0, Bits{});
            } catch (const runtime_error& error) {
                cerr << error.what() << " at " << k << ' ' << width << '\n';
                return 3;
            }
            cout << (found ? "YES " : "NO ") << k << ' ' << width << ' '
                 << candidate.nodes << ' ' << candidate.leaves;
            if (found) {
                for (int offset : candidate.offsets) cout << ' ' << offset;
            }
            cout << endl;
            if (found) {
                // A window can gain at most one selected integer when it gains one endpoint.
                first_width = width + 1;
                break;
            }
            if (Clock::now() >= deadline) return 3;
        }
        if (!found) return 0;
    }
}
