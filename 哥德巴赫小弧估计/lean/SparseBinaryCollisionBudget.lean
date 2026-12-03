import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset
open scoped Asymptotics Topology

namespace Goldbach.PrivateResearch.FrozenFarey

/-- The exponent in each signed choice is its `Fin k` coordinate plus one. -/
abbrev SparseBinaryChoice (k : ℕ) := Fin 8 → Bool × Fin k

private noncomputable def collisionFiber (k R : ℕ) (i j : Fin 8) :
    Finset (SparseBinaryChoice k) := by
  classical
  exact univ.filter fun a => i ≠ j ∧ ((a i).2 : ℕ) ≤ (a j).2 ∧
    ((a j).2 : ℕ) - (a i).2 ≤ R

/-- Choices with two distinct positions whose exponents differ by at most `R`.
The positions are oriented from the smaller exponent to the larger one. -/
noncomputable def sparseBinaryCollisions (k R : ℕ) : Finset (SparseBinaryChoice k) := by
  classical
  exact (univ : Finset (Fin 8 × Fin 8)).biUnion fun p => collisionFiber k R p.1 p.2

theorem mem_sparseBinaryCollisions_iff {k R : ℕ} {a : SparseBinaryChoice k} :
    a ∈ sparseBinaryCollisions k R ↔ ∃ i j : Fin 8,
      i ≠ j ∧ ((a i).2 : ℕ) ≤ (a j).2 ∧ ((a j).2 : ℕ) - (a i).2 ≤ R := by
  classical
  simp only [sparseBinaryCollisions, mem_biUnion, mem_univ, true_and, Prod.exists,
    collisionFiber, mem_filter]

private theorem card_collisionFiber_le (k R : ℕ) (i j : Fin 8) :
    (collisionFiber k R i j).card ≤ 256 * k ^ 7 * (R + 1) := by
  classical
  let encode (a : SparseBinaryChoice k) :
      (Fin 8 → Bool) × (Fin 7 → Fin k) × Fin (R + 1) :=
    (fun p => (a p).1, fun p => (a (j.succAbove p)).2,
      ⟨(((a j).2 : ℕ) - (a i).2) % (R + 1), Nat.mod_lt _ (Nat.succ_pos R)⟩)
  have hc : (collisionFiber k R i j).card ≤
      (univ : Finset ((Fin 8 → Bool) × (Fin 7 → Fin k) × Fin (R + 1))).card := by
    apply card_le_card_of_injOn encode
    · intro a _
      exact mem_univ _
    · intro a ha b hb hab
      obtain ⟨hij, hia, hda⟩ := (mem_filter.mp ha).2
      obtain ⟨_, hib, hdb⟩ := (mem_filter.mp hb).2
      have hRest (p : Fin 7) : (a (j.succAbove p)).2 = (b (j.succAbove p)).2 :=
        congrArg (fun x => x.2.1 p) hab
      have hi : ((a i).2 : ℕ) = (b i).2 := by
        obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq hij
        have h := hRest p
        rw [hp] at h
        exact congrArg Fin.val h
      have hd : ((a j).2 : ℕ) - (a i).2 = ((b j).2 : ℕ) - (b i).2 := by
        have h := congrArg (fun x => x.2.2.val) hab
        change (((a j).2 : ℕ) - (a i).2) % (R + 1) =
          (((b j).2 : ℕ) - (b i).2) % (R + 1) at h
        simpa only [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hda),
          Nat.mod_eq_of_lt (Nat.lt_succ_of_le hdb)] using h
      funext p
      apply Prod.ext
      · exact congrArg (fun x => x.1 p) hab
      · by_cases hp : p = j
        · subst p
          apply Fin.ext
          omega
        · obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hp
          simpa only [hq] using hRest q
  simpa [Fintype.card_fun, mul_assoc] using hc

/-- Marking one of at most `8 × 8` pairs reduces to seven free exponents
and one bounded difference, while all eight signs remain free. -/
theorem card_sparseBinaryCollisions_le (k R : ℕ) :
    (sparseBinaryCollisions k R).card ≤ 16384 * (R + 1) * k ^ 7 := by
  classical
  unfold sparseBinaryCollisions
  calc
    _ ≤ ∑ p : Fin 8 × Fin 8, (collisionFiber k R p.1 p.2).card := card_biUnion_le
    _ ≤ ∑ _p : Fin 8 × Fin 8, 256 * k ^ 7 * (R + 1) :=
      sum_le_sum fun p _ => card_collisionFiber_le k R p.1 p.2
    _ = _ := by simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod,
      Fintype.card_fin]; ring

private def sparseBinarySign (b : Bool) : ℤ := if b then 1 else -1

/-- The signed sum of powers with exponent range `1, …, k`. -/
def sparseBinaryShift {k : ℕ} (a : SparseBinaryChoice k) : ℤ :=
  ∑ i, sparseBinarySign (a i).1 * (2 : ℤ) ^ (((a i).2 : ℕ) + 1)

theorem sparseBinaryShift_natAbs_le {k : ℕ} (a : SparseBinaryChoice k) :
    (sparseBinaryShift a).natAbs ≤ 8 * 2 ^ k := by
  unfold sparseBinaryShift
  calc
    _ ≤ ∑ i : Fin 8, (sparseBinarySign (a i).1 * (2 : ℤ) ^ (((a i).2 : ℕ) + 1)).natAbs :=
      Int.natAbs_sum_le _ _
    _ ≤ ∑ _i : Fin 8, 2 ^ k := by
      apply sum_le_sum
      intro i _
      have hs : (sparseBinarySign (a i).1).natAbs = 1 := by
        cases (a i).1 <;> simp [sparseBinarySign]
      rw [Int.natAbs_mul, Int.natAbs_pow, hs, one_mul]
      exact Nat.pow_le_pow_right Nat.zero_lt_two (Nat.succ_le_of_lt (a i).2.isLt)
    _ = _ := by simp

theorem two_dvd_sparseBinaryShift_natAbs {k : ℕ} (a : SparseBinaryChoice k) :
    2 ∣ (sparseBinaryShift a).natAbs := by
  have hz : (2 : ℤ) ∣ sparseBinaryShift a := by
    unfold sparseBinaryShift
    apply Finset.dvd_sum
    intro i _
    refine ⟨sparseBinarySign (a i).1 * 2 ^ ((a i).2 : ℕ), ?_⟩
    rw [pow_succ]
    ring
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hz)

/-- The collision contribution at nonzero shifts, with the Fourier expansion's
normalization and with both signs of each nonzero shift included. -/
noncomputable def sparseBinaryCollisionPairing (k R : ℕ) (W : ℕ → ℝ) : ℝ := by
  classical
  exact (∑ a ∈ (sparseBinaryCollisions k R).filter (fun a =>
    0 < (sparseBinaryShift a).natAbs), W (sparseBinaryShift a).natAbs) / (k : ℝ) ^ 8

theorem sparseBinaryCollisionPairing_le (k R : ℕ) (hk : 0 < k) (W : ℕ → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hW : ∀ h : ℕ, 0 < h → 2 ∣ h → h ≤ 8 * 2 ^ k → W h ≤ M) :
    sparseBinaryCollisionPairing k R W ≤ 16384 * ((R : ℝ) + 1) * M / (k : ℝ) := by
  classical
  let S := (sparseBinaryCollisions k R).filter (fun a => 0 < (sparseBinaryShift a).natAbs)
  have hcardN : S.card ≤ 16384 * (R + 1) * k ^ 7 :=
    (card_filter_le _ _).trans (card_sparseBinaryCollisions_le k R)
  have hcard : (S.card : ℝ) ≤ 16384 * ((R : ℝ) + 1) * (k : ℝ) ^ 7 := by
    exact_mod_cast hcardN
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  change (∑ a ∈ S, W (sparseBinaryShift a).natAbs) / (k : ℝ) ^ 8 ≤ _
  rw [div_le_iff₀ (pow_pos hkR 8)]
  calc
    _ ≤ ∑ _a ∈ S, M := by
      apply sum_le_sum
      intro a ha
      exact hW _ (mem_filter.mp ha).2 (two_dvd_sparseBinaryShift_natAbs a)
        (sparseBinaryShift_natAbs_le a)
    _ = (S.card : ℝ) * M := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (16384 * ((R : ℝ) + 1) * (k : ℝ) ^ 7) * M :=
      mul_le_mul_of_nonneg_right hcard hM
    _ = _ := by field_simp [hkR.ne']

/-- An even-shift sieve bound with square-root logarithmic loss pays for
collisions at cost `O((n+1)(R+1)/√k)`, with the explicit constant below. -/
theorem sparseBinaryCollisionPairing_le_of_sieve (n k R : ℕ) (hk : 0 < k) (W : ℕ → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hW : ∀ h : ℕ, 0 < h → 2 ∣ h →
      W h ≤ C * ((n : ℝ) + 1) * Real.sqrt (4 * (Nat.log 2 h : ℝ) + 1)) :
    sparseBinaryCollisionPairing k R W ≤
      81920 * C * ((n : ℝ) + 1) * ((R : ℝ) + 1) / Real.sqrt (k : ℝ) := by
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have hs : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
  have hbound (h : ℕ) (hh : 0 < h) (he : 2 ∣ h) (hle : h ≤ 8 * 2 ^ k) :
      W h ≤ 5 * C * ((n : ℝ) + 1) * Real.sqrt (k : ℝ) := by
    have hpow : (8 : ℕ) * 2 ^ k = 2 ^ (k + 3) := by rw [pow_add]; ring
    have hlog : Nat.log 2 h ≤ k + 3 := by
      simpa only [hpow, Nat.log_pow Nat.one_lt_two] using Nat.log_mono_right (b := 2) hle
    have hlogR : (Nat.log 2 h : ℝ) ≤ (k : ℝ) + 3 := by exact_mod_cast hlog
    have hroot : Real.sqrt (4 * (Nat.log 2 h : ℝ) + 1) ≤ 5 * Real.sqrt (k : ℝ) := by
      apply (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hkR.le]
      linarith only [hlogR, hk1]
    calc
      _ ≤ _ := hW h hh he
      _ ≤ C * ((n : ℝ) + 1) * (5 * Real.sqrt (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = _ := by ring
  calc
    _ ≤ 16384 * ((R : ℝ) + 1) * (5 * C * ((n : ℝ) + 1) * Real.sqrt (k : ℝ)) / (k : ℝ) :=
      sparseBinaryCollisionPairing_le k R hk W (by positivity) hbound
    _ = _ := by
      apply (div_eq_div_iff hkR.ne' hs.ne').2
      calc
        _ = 81920 * C * ((n : ℝ) + 1) * ((R : ℝ) + 1) * Real.sqrt (k : ℝ) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hkR.le]

/-- The sum of absolute weights on nonzero collision shifts is `o(n)` whenever
`(R+1)/√k → 0` and the weights obey the given uniform sieve bound. -/
theorem isLittleO_sparseBinaryCollisionPairing_abs_of_sieve {k R : ℕ → ℕ}
    (hk : ∀ n, 0 < k n)
    (hr : Tendsto (fun n => ((R n : ℝ) + 1) / Real.sqrt (k n : ℝ)) atTop (𝓝 0))
    (W : ℕ → ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hW : ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 0 < h → 2 ∣ h →
      |W n h| ≤ C * ((n : ℝ) + 1) * Real.sqrt (4 * (Nat.log 2 h : ℝ) + 1)) :
    (fun n => sparseBinaryCollisionPairing (k n) (R n) (fun h => |W n h|))
      =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hlim : Tendsto (fun n =>
      163840 * C * (((R n : ℝ) + 1) / Real.sqrt (k n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul (163840 * C)
  filter_upwards [hW, hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop (1 : ℕ)]
    with n hWn hεn hn
  have hnonneg :
      0 ≤ sparseBinaryCollisionPairing (k n) (R n) (fun h => |W n h|) := by
    unfold sparseBinaryCollisionPairing
    positivity
  have hscale : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    exact_mod_cast (show n + 1 ≤ 2 * n by omega)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  calc
    _ ≤ 81920 * C * ((n : ℝ) + 1) * ((R n : ℝ) + 1) / Real.sqrt (k n : ℝ) :=
      sparseBinaryCollisionPairing_le_of_sieve n (k n) (R n) (hk n) _ hC hWn
    _ = (81920 * C * (((R n : ℝ) + 1) / Real.sqrt (k n : ℝ))) * ((n : ℝ) + 1) := by ring
    _ ≤ (81920 * C * (((R n : ℝ) + 1) / Real.sqrt (k n : ℝ))) * (2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = (163840 * C * (((R n : ℝ) + 1) / Real.sqrt (k n : ℝ))) * (n : ℝ) := by ring
    _ ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_right hεn.le (Nat.cast_nonneg n)

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.card_sparseBinaryCollisions_le
#print axioms Goldbach.PrivateResearch.FrozenFarey.sparseBinaryCollisionPairing_le_of_sieve
#print axioms Goldbach.PrivateResearch.FrozenFarey.isLittleO_sparseBinaryCollisionPairing_abs_of_sieve
