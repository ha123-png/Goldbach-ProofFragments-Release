module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient

public section

open scoped BigOperators

namespace Goldbach.PrivateResearch

private theorem coprime_shift_right {a g s : ℕ} (ha : a.Coprime (g * s)) (j : ℕ) :
    (a + j * s).Coprime s :=
  (Nat.coprime_add_mul_right_left a s j).mpr (ha.coprime_dvd_right (dvd_mul_left s g))

/-- A shift by a multiple of the complementary factor introduces no common
factor with that complementary factor. -/
theorem gcd_shift_mul_eq_gcd {a g s : ℕ} (ha : a.Coprime (g * s)) (j : ℕ) :
    (a + j * s).gcd (g * s) = (a + j * s).gcd g := by
  apply Nat.dvd_antisymm
  · have h := (coprime_shift_right ha j).coprime_dvd_left
      (Nat.gcd_dvd_left (a + j * s) (g * s))
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (h.dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _))
  · exact Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_right g s)

private theorem card_shift_dvd_le {a g s d : ℕ} (ha : a.Coprime (g * s))
    (hd : d ∈ g.divisors) :
    ((Finset.range g).filter (fun j => d ∣ a + j * s)).card ≤ g / d := by
  let J := (Finset.range g).filter (fun j => d ∣ a + j * s)
  change J.card ≤ _
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
  rw [← Finset.card_range (g / d)]
  apply Finset.card_le_card_of_injOn (fun j : ℕ => j / d)
  · intro j hj
    obtain ⟨hjg, _⟩ := Finset.mem_filter.mp hj
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hdpos).mpr
    simpa only [Nat.div_mul_cancel hdg] using Finset.mem_range.mp hjg
  · intro j hj k hk hquot
    obtain ⟨_, hjd⟩ := Finset.mem_filter.mp hj
    obtain ⟨_, hkd⟩ := Finset.mem_filter.mp hk
    have hc : d.Coprime s := (coprime_shift_right ha j).coprime_dvd_left hjd
    have hmod : Nat.ModEq d (a + j * s) (a + k * s) :=
      (Nat.modEq_zero_iff_dvd.mpr hjd).trans (Nat.modEq_zero_iff_dvd.mpr hkd).symm
    have hmod' : Nat.ModEq d j k :=
      Nat.ModEq.cancel_right_of_coprime hc.gcd_eq_one (Nat.ModEq.add_left_cancel' a hmod)
    change j / d = k / d at hquot
    calc
      j = d * (j / d) + j % d := (Nat.div_add_mod j d).symm
      _ = d * (k / d) + k % d := by rw [hquot, show j % d = k % d from hmod']
      _ = k := Nat.div_add_mod k d

/-- Average denominator loss under the `g` equally spaced shifts of a
reduced fraction with denominator `g * s`. -/
theorem sum_gcd_shift_le (a g s : ℕ) (ha : a.Coprime (g * s)) :
    (∑ j ∈ Finset.range g, (a + j * s).gcd (g * s)) ≤ g * g.divisors.card := by
  by_cases hg : g = 0
  · simp [hg]
  have hgpos := Nat.pos_of_ne_zero hg
  have hDivisors (j : ℕ) : ((a + j * s).gcd g).divisors =
      g.divisors.filter (fun d => d ∣ a + j * s) := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hg, (Nat.gcd_pos_of_pos_right _ hgpos).ne', and_comm]
  calc
    _ = ∑ j ∈ Finset.range g, ∑ d ∈ g.divisors,
        if d ∣ a + j * s then d.totient else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [gcd_shift_mul_eq_gcd ha j, ← Nat.sum_totient ((a + j * s).gcd g),
        hDivisors, Finset.sum_filter]
    _ = ∑ d ∈ g.divisors, ∑ j ∈ Finset.range g,
        if d ∣ a + j * s then d.totient else 0 := Finset.sum_comm
    _ ≤ ∑ _d ∈ g.divisors, g := by
      apply Finset.sum_le_sum
      intro d hd
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact (Nat.mul_le_mul (card_shift_dvd_le ha hd) (Nat.totient_le d)).trans
        (Nat.div_mul_le_self g d)
    _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

/-- Version indexed by a divisor of the original denominator. -/
theorem sum_gcd_shift_div_le {a q g : ℕ} (ha : a.Coprime q) (hg : g ∣ q) :
    (∑ j ∈ Finset.range g, (a + j * (q / g)).gcd q) ≤ g * g.divisors.card := by
  have hq : g * (q / g) = q := Nat.mul_div_cancel' hg
  simpa only [hq] using sum_gcd_shift_le a g (q / g) (by simpa only [hq] using ha)

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.gcd_shift_mul_eq_gcd
#print axioms Goldbach.PrivateResearch.sum_gcd_shift_div_le
