import NearRootCompositePrimeSpike
import Mathlib.NumberTheory.Primorial

open Finset Filter

namespace Goldbach.PrivateResearch

def smallPrimeCutoff (n : ℕ) : ℕ := Nat.log 2 n / 2000

/-- The entire primorial up to a logarithmic cutoff is an allowable choice
of the auxiliary modulus in the near-root spike transfer. -/
theorem primorial_cutoff_admissible {n : ℕ} (hn : 0 < n) :
    0 < primorial (smallPrimeCutoff n) ∧
      ((primorial (smallPrimeCutoff n) : ℕ) : ℝ) ≤ (n : ℝ)^(1/1000 : ℝ) := by
  refine ⟨primorial_pos _,?_⟩
  let z := smallPrimeCutoff n
  have hz : 2*z*1000 ≤ Nat.log 2 n := by unfold z smallPrimeCutoff; omega
  have hN : (primorial z)^1000 ≤ n := calc
    _ ≤ (4^z)^1000 := Nat.pow_le_pow_left (primorial_le_four_pow _) _
    _ = 2^(2*z*1000) := by rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul, Nat.mul_assoc]
    _ ≤ n := Nat.pow_le_of_le_log hn.ne' hz
  rw [one_div, Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num)]
  norm_cast

theorem minFac_gt_of_primorial_coprime {d z : ℕ} (hd : 1 < d) (hc : d.Coprime (primorial z)) :
    z < d.minFac := by
  have hp := Nat.minFac_prime (by omega : d ≠ 1)
  by_contra! h
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd d)
    (hp.dvd_primorial_iff.mpr h) hc

theorem shortFactor_prime_of_square_cutoff {d z : ℕ} (hd : 1 < d)
    (hc : d.Coprime (primorial z)) (hSize : d ≤ z^2) : d.Prime := by
  by_contra h
  have hb := Nat.minFac_sq_le_self (by omega : 0 < d) h
  have hf := minFac_gt_of_primorial_coprime hd hc
  nlinarith

/-- In the upper prime range, each surviving frequency is a semiprime:
the complementary factor is itself a prime exceeding the sieve cutoff. -/
theorem primorial_pair_support {n k z d p : ℕ}
    (hk : k ≤ n) (hm : (d,p) ∈ unitLongPrimePairs ⌊(n : ℝ)^(21/40 : ℝ)⌋₊ k (primorial z)) :
    z < d ∧ p ≤ n/(z+1) ∧ (n < (z^2+1)*p → d.Prime) := by
  obtain ⟨hPair,hd,_,hp,hcop⟩ := mem_filter.mp hm
  have hprod : d*p = k := (Nat.mem_divisorsAntidiagonal.mp hPair).1
  have hc : d.Coprime (primorial z) := Nat.Coprime.of_dvd_left (dvd_mul_right d p) hcop
  have hd' := (minFac_gt_of_primorial_coprime hd hc).trans_le (Nat.minFac_le (by omega : 0 < d))
  refine ⟨hd', (Nat.le_div_iff_mul_le (by omega)).mpr ?_, ?_⟩
  · calc
      p*(z+1) ≤ p*d := Nat.mul_le_mul_left p hd'
      _ ≤ n := by rwa [Nat.mul_comm, hprod]
  · intro hr
    apply shortFactor_prime_of_square_cutoff hd hc
    by_contra! hl
    exact (not_le_of_gt hr) ((Nat.mul_le_mul_right p hl).trans (hprod ▸ hk))

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.primorial_cutoff_admissible
#print axioms Goldbach.PrivateResearch.primorial_pair_support
