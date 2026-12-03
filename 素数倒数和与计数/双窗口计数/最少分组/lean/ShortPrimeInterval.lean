import LmoRough
import Mathlib.Tactic.LinearCombination

namespace MertensShortPrimeInterval

open Finset MertensLmo

private theorem phi_succ (p x : ℕ) :
    phi p (x + 1) = phi p x + if Rough p (x + 1) then 1 else 0 := by
  have hIcc : Icc 1 (x + 1) = insert (x + 1) (Icc 1 x) := by
    ext n
    simp only [mem_Icc, mem_insert]
    omega
  have hn : x + 1 ∉ (Icc 1 x).filter (Rough p) := by simp
  by_cases hr : Rough p (x + 1) <;> simp [phi, roughs, hIcc, filter_insert, hr, hn]

private theorem primes_below_eight_dvd : ∀ q : Fin 8, q.val.Prime → q.val ∣ 210 := by
  decide +kernel

private theorem rough_periodic (n : ℕ) : Rough 8 (n + 210) ↔ Rough 8 n := by
  rw [rough_iff, rough_iff]
  constructor
  · intro h q hq hd
    by_contra! hq8
    exact (Nat.not_le_of_gt hq8)
      (h q hq (dvd_add hd (primes_below_eight_dvd ⟨q, hq8⟩ hq)))
  · intro h q hq hd
    by_contra! hq8
    exact (Nat.not_le_of_gt hq8)
      (h q hq ((Nat.dvd_add_iff_left (primes_below_eight_dvd ⟨q, hq8⟩ hq)).mpr hd))

private theorem phi_periodic (x : ℕ) : phi 8 (x + 210) = phi 8 x + 48 := by
  induction x with
  | zero => decide +kernel
  | succ x ih =>
    rw [show x + 1 + 210 = x + 210 + 1 by omega, phi_succ 8 (x + 210), phi_succ 8 x, ih]
    rw [show x + 210 + 1 = x + 1 + 210 by omega]
    simp only [rough_periodic (x + 1)]
    omega

private theorem phi_period_multiple (x k : ℕ) :
    phi 8 (x + 210 * k) = phi 8 x + 48 * (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, phi_periodic, ih]
    omega

private def ErrorBound (p : ℕ) (D N lo hi : ℤ) : Prop :=
  ∀ x : ℕ, lo ≤ D * phi p x - N * (x : ℤ) ∧ D * phi p x - N * (x : ℤ) ≤ hi

private theorem error_values (x : Fin 210) :
    (-270 : ℤ) ≤ 210 * phi 8 x.val - 48 * (x.val : ℤ) ∧
    210 * phi 8 x.val - 48 * (x.val : ℤ) ≤ 318 := by
  have h : ∀ i : Fin 210, (-270 : ℤ) ≤ 210 * phi 8 i.val - 48 * (i.val : ℤ) ∧
      210 * phi 8 i.val - 48 * (i.val : ℤ) ≤ 318 := by decide +kernel
  exact h x

private theorem error_base : ErrorBound 8 210 48 (-270) 318 := by
  intro x
  obtain ⟨hl, hu⟩ := error_values ⟨x % 210, Nat.mod_lt _ (by decide)⟩
  have hx := Nat.mod_add_div x 210
  have hphi := phi_period_multiple (x % 210) (x / 210)
  rw [hx] at hphi
  change (-270 : ℤ) ≤ 210 * phi 8 (x % 210) - 48 * ((x % 210 : ℕ) : ℤ) at hl
  change 210 * phi 8 (x % 210) - 48 * ((x % 210 : ℕ) : ℤ) ≤ 318 at hu
  change (-270 : ℤ) ≤ 210 * phi 8 x - 48 * (x : ℤ) ∧ 210 * phi 8 x - 48 * (x : ℤ) ≤ 318
  omega

private theorem phi_eq_of_no_prime {p q : ℕ} (hpq : p ≤ q)
    (hs : ∀ t : ℕ, p ≤ t → t < q → ¬ t.Prime) (x : ℕ) :
    phi q x = phi p x := by
  induction q with
  | zero =>
    have he : p = 0 := by omega
    rw [he]
  | succ q ih =>
    by_cases hp : p ≤ q
    · rw [phi_skip (hs q hp (Nat.lt_succ_self q))]
      exact ih hp (fun t ht htq => hs t ht (htq.trans (Nat.lt_succ_self q)))
    · have he : p = q + 1 := by omega
      rw [he]

private theorem error_skip {p q : ℕ} {D N lo hi : ℤ}
    (hpq : p ≤ q) (hs : ∀ t : Fin q, p ≤ t.val → ¬ t.val.Prime)
    (h : ErrorBound p D N lo hi) : ErrorBound q D N lo hi := by
  intro x
  rw [phi_eq_of_no_prime hpq (fun t ht htq => hs ⟨t, htq⟩ ht)]
  exact h x

private theorem error_step {p : ℕ} {D N lo hi : ℤ} (hp : p.Prime) (hN : 0 ≤ N)
    (h : ErrorBound p D N lo hi) :
    ErrorBound (p + 1) (D * p) (N * ((p : ℤ) - 1)) (p * (lo - hi))
      (p * (hi - lo) + N * ((p : ℤ) - 1)) := by
  intro x
  let y : ℕ := x / p
  let r : ℕ := x % p
  have hdiv : (x : ℤ) = (p : ℤ) * (y : ℤ) + (r : ℤ) := by
    exact_mod_cast ((Nat.mod_add_div x p).symm.trans (Nat.add_comm _ _))
  have hp0 : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  have hrle : (r : ℤ) ≤ (p : ℤ) - 1 := by
    have hr : r < p := Nat.mod_lt x hp.pos
    omega
  have he : (D * p) * phi (p + 1) x - (N * ((p : ℤ) - 1)) * (x : ℤ) =
      (p : ℤ) * ((D * phi p x - N * (x : ℤ)) - (D * phi p y - N * (y : ℤ))) + N * (r : ℤ) := by
    rw [phi_step hp]
    change (D * p) * (phi p x - phi p y) - (N * ((p : ℤ) - 1)) * (x : ℤ) = _
    linear_combination N * hdiv
  rw [he]
  constructor
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub (h x).1 (h y).2) hp0).trans
      (le_add_of_nonneg_right (mul_nonneg hN hr0))
  · exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub (h x).2 (h y).1) hp0)
      (mul_le_mul_of_nonneg_left hrle hN)

private theorem error_through_11 : ErrorBound 12 2310 480 (-6468) 6948 :=
  error_step (p := 11) (by decide) (by decide)
    (error_skip (q := 11) (by decide) (by decide +kernel) error_base)

private theorem error_through_13 : ErrorBound 14 30030 5760 (-174408) 180168 :=
  error_step (p := 13) (by decide) (by decide)
    (error_skip (q := 13) (by decide) (by decide +kernel) error_through_11)

private theorem error_through_17 : ErrorBound 18 510510 92160 (-6027792) 6119952 :=
  error_step (p := 17) (by decide) (by decide)
    (error_skip (q := 17) (by decide) (by decide +kernel) error_through_13)

private theorem error_through_19 : ErrorBound 20 9699690 1658880 (-230807136) 232466016 :=
  error_step (p := 19) (by decide) (by decide)
    (error_skip (q := 19) (by decide) (by decide +kernel) error_through_17)

private theorem error_through_23 : ErrorBound 24 223092870 36495360 (-10655282496) 10691777856 :=
  error_step (p := 23) (by decide) (by decide)
    (error_skip (q := 23) (by decide) (by decide +kernel) error_through_19)

private theorem error_through_29 : ErrorBound 30 6469693230 1021870080 (-619064750208) 620086620288 :=
  error_step (p := 29) (by decide) (by decide)
    (error_skip (q := 29) (by decide) (by decide +kernel) error_through_23)

private theorem error_through_31 : ErrorBound 32 200560490130 30656102400 (-38413692485376) 38444348587776 :=
  error_step (p := 31) (by decide) (by decide)
    (error_skip (q := 31) (by decide) (by decide +kernel) error_through_29)

private theorem prime_difference_le_phi {p a b : ℕ} (ha : p ≤ a + 1) (hab : a ≤ b) :
    (Nat.primeCounting b : ℤ) - (Nat.primeCounting a : ℤ) ≤ phi p b - phi p a := by
  have hPsub : Nat.primesLE a ⊆ Nat.primesLE b := Nat.primesLE_mono hab
  have hRsub : roughs p a ⊆ roughs p b := by
    intro n hn
    obtain ⟨⟨hn1, hna⟩, hr⟩ := mem_roughs.mp hn
    exact mem_roughs.mpr ⟨⟨hn1, hna.trans hab⟩, hr⟩
  have hsub : Nat.primesLE b \ Nat.primesLE a ⊆ roughs p b \ roughs p a := by
    intro n hn
    obtain ⟨hb, hna⟩ := mem_sdiff.mp hn
    obtain ⟨hnb, hnP⟩ := Nat.mem_primesLE.mp hb
    have han : a < n := by
      by_contra! hna'
      exact hna (Nat.mem_primesLE.mpr ⟨hna', hnP⟩)
    have hr : Rough p n := Or.inr (by rw [hnP.minFac_eq]; omega)
    exact mem_sdiff.mpr ⟨mem_roughs.mpr ⟨⟨hnP.one_lt.le, hnb⟩, hr⟩,
      fun hn' => (not_le_of_gt han) (mem_roughs.mp hn').1.2⟩
  have hP := card_sdiff_add_card_eq_card hPsub
  have hR := card_sdiff_add_card_eq_card hRsub
  simp only [Nat.primesLE_card_eq_primeCounting] at hP
  have hc := card_le_card hsub
  unfold phi
  omega

private theorem prime_interval_of_error {p a b : ℕ} {D N lo hi : ℤ}
    (h : ErrorBound p D N lo hi) (hD : 0 ≤ D) (ha : p ≤ a + 1) (hab : a ≤ b) :
    D * (Nat.primeCounting b - Nat.primeCounting a : ℕ) ≤
      N * (b - a : ℕ) + (hi - lo) := by
  have hp := mul_le_mul_of_nonneg_left (prime_difference_le_phi ha hab) hD
  have he := sub_le_sub (h b).2 (h a).1
  rw [Int.ofNat_sub (Nat.monotone_primeCounting hab), Int.ofNat_sub hab]
  calc
    _ ≤ D * (phi p b - phi p a) := hp
    _ = (D * phi p b - N * (b : ℤ)) - (D * phi p a - N * (a : ℤ)) +
          N * ((b : ℤ) - (a : ℤ)) := by ring
    _ ≤ _ := by simpa only [add_comm] using
      add_le_add_right he (N * ((b : ℤ) - (a : ℤ)))

/-- The eleven-prime density and its scaled rounding allowance. -/
theorem prime_counting_interval_31 {a b : ℕ} (ha : 31 ≤ a) (hab : a ≤ b) :
    200560490130 * (Nat.primeCounting b - Nat.primeCounting a) ≤
      30656102400 * (b - a) + 76858041073152 := by
  have h := prime_interval_of_error error_through_31 (by decide) (by omega : 32 ≤ a + 1) hab
  norm_num at h
  exact_mod_cast h

/-- A short-interval upper bound with slope 0.153 and allowance 384. -/
theorem prime_counting_interval_153 {a b : ℕ} (ha : 31 ≤ a) (hab : a ≤ b) :
    1000 * (Nat.primeCounting b - Nat.primeCounting a) ≤ 153 * (b - a) + 384000 := by
  have h := prime_counting_interval_31 ha hab
  omega

/-- A short-interval upper bound with slope 0.158 and allowance 192. -/
theorem prime_counting_interval_158 {a b : ℕ} (ha : 29 ≤ a) (hab : a ≤ b) :
    1000 * (Nat.primeCounting b - Nat.primeCounting a) ≤ 158 * (b - a) + 192000 := by
  have h := prime_interval_of_error error_through_29 (by decide) (by omega : 30 ≤ a + 1) hab
  norm_num at h
  have he : 6469693230 * (Nat.primeCounting b - Nat.primeCounting a) ≤
      1021870080 * (b - a) + 1239151370496 := by exact_mod_cast h
  omega

/-- A short-interval upper bound with slope 0.164 and allowance 96. -/
theorem prime_counting_interval_164 {a b : ℕ} (ha : 23 ≤ a) (hab : a ≤ b) :
    1000 * (Nat.primeCounting b - Nat.primeCounting a) ≤ 164 * (b - a) + 96000 := by
  have h := prime_interval_of_error error_through_23 (by decide) (by omega : 24 ≤ a + 1) hab
  norm_num at h
  have he : 223092870 * (Nat.primeCounting b - Nat.primeCounting a) ≤
      36495360 * (b - a) + 21347060352 := by exact_mod_cast h
  omega

end MertensShortPrimeInterval
