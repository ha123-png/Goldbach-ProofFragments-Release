import FejerSmallCenterModel
import NearRootRationalModel
import RamanujanCoprimeEvaluation
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

private noncomputable def reducedRamanujan (q : ℕ) (h : ℤ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), integerFourierPhase h ((a : ℝ) / q)

private theorem rationalPhase_eq_stdAddChar (q : ℕ) [NeZero q] (h : ℤ) (a : ℕ) :
    integerFourierPhase h ((a : ℝ) / q) = ZMod.stdAddChar ((h : ZMod q) * (a : ZMod q)) := by
  rw [show (h : ZMod q) * (a : ZMod q) = ((h * (a : ℤ) : ℤ) : ZMod q) by simp,
    ZMod.stdAddChar_coe, integerFourierPhase]
  congr 1
  push_cast
  ring

private theorem reducedRamanujan_eq_units (q : ℕ) [NeZero q] (h : ℤ) :
    reducedRamanujan q h = ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((h : ZMod q) * (u : ZMod q)) := by
  classical
  symm
  unfold reducedRamanujan
  apply Finset.sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q).val)
  · intro u _
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ huv
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun k : ℕ => (k : ZMod q)) huv
  · intro a ha
    obtain ⟨hlt, hc⟩ := mem_filter.mp ha
    refine ⟨ZMod.unitOfCoprime a hc, mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (mem_range.mp hlt)]
  · intro u _
    rw [rationalPhase_eq_stdAddChar, ZMod.natCast_zmod_val]

private theorem conj_reducedRamanujan (q : ℕ) (h : ℤ) :
    conj (reducedRamanujan q h) = reducedRamanujan q (-h) := by
  have hPhase (t : ℝ) : conj (integerFourierPhase h t) = integerFourierPhase (-h) t := by
    rw [integerFourierPhase, integerFourierPhase, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  simp only [reducedRamanujan, hPhase, map_sum]

private theorem norm_reducedRamanujan_neg (q : ℕ) (h : ℤ) :
    ‖reducedRamanujan q (-h)‖ = ‖reducedRamanujan q h‖ := by
  rw [← conj_reducedRamanujan, Complex.norm_conj]

/-- The exact reduced-residue phase sum for a squarefree modulus.
The coprime phase evaluation is from the verified community module
`Conjectures.Goldbach.RamanujanCoprimeMoebius`. -/
private theorem reducedRamanujan_nat_eq (q k : ℕ) (hq : 0 < q) (hsq : Squarefree q) :
    reducedRamanujan q (k : ℤ) =
      ((q.gcd k).totient : ℂ) * (ArithmeticFunction.moebius (q / q.gcd k) : ℂ) := by
  classical
  let d := q.gcd k
  let r := q / d
  let b := k / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hq
  have hdq : d ∣ q := Nat.gcd_dvd_left _ _
  have hdk : d ∣ k := Nat.gcd_dvd_right _ _
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
  have hrq : r ∣ q := Nat.div_dvd_of_dvd hdq
  have hqFac : q = d * r := (Nat.mul_div_cancel' hdq).symm
  have hkFac : k = d * b := (Nat.mul_div_cancel' hdk).symm
  have hCoprime : d.Coprime r :=
    ((Nat.coprime_div_gcd_of_squarefree (n := k) hsq).coprime_dvd_right hdk).symm
  have hb : b.Coprime r := (Nat.coprime_div_gcd_div_gcd hd).symm
  let : NeZero q := ⟨hq.ne'⟩
  let : NeZero r := ⟨hr.ne'⟩
  let f := ZMod.unitsMap hrq
  have hf : Function.Surjective f := ZMod.unitsMap_surjective hrq
  have hTot : q.totient = d.totient * r.totient := hqFac ▸ Nat.totient_mul hCoprime
  have hFiber (v : (ZMod r)ˣ) : Fintype.card {u // f u = v} = d.totient := by
    have he : {u // f u = v} ≃ f.ker := MonoidHom.fiberEquivKerOfSurjective hf v
    have hker := Subgroup.card_ker_mul_card_of_surjective hf
    simp only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hker
    rw [Fintype.card_congr he]
    exact Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr hr) (hker.trans hTot)
  have hPhase (u : (ZMod q)ˣ) :
      ZMod.stdAddChar ((k : ZMod q) * (u : ZMod q)) =
        ZMod.stdAddChar ((b : ZMod r) * (f u : ZMod r)) := by
    let a := (u : ZMod q).val
    have hu : (u : ZMod q) = (a : ZMod q) := (ZMod.natCast_zmod_val _).symm
    have hv : (f u : ZMod r) = (a : ZMod r) := by
      change (ZMod.unitsMap hrq u : ZMod r) = _
      rw [ZMod.unitsMap_val, hu, ZMod.cast_natCast hrq]
    rw [hu, hv, ← Int.cast_natCast k, ← Int.cast_natCast b,
      ← rationalPhase_eq_stdAddChar, ← rationalPhase_eq_stdAddChar]
    have hAngle : (k : ℝ) * ((a : ℝ) / q) = (b : ℝ) * ((a : ℝ) / r) := by
      rw [show (k : ℝ) = (d : ℝ) * (b : ℝ) by exact_mod_cast hkFac,
        show (q : ℝ) = (d : ℝ) * (r : ℝ) by exact_mod_cast hqFac]
      field_simp [Nat.cast_ne_zero.mpr hd.ne', Nat.cast_ne_zero.mpr hr.ne']
    simp only [integerFourierPhase, Int.cast_natCast, hAngle]
  have hCoprimeEval : reducedRamanujan r (b : ℤ) = (ArithmeticFunction.moebius r : ℂ) := by
    rw [← coprime_ramanujan_eval r b hr hb]
    unfold reducedRamanujan
    apply sum_congr rfl
    intro a _
    unfold integerFourierPhase
    congr 1
    push_cast
    ring
  have hReduced : reducedRamanujan q (k : ℤ) = (d.totient : ℂ) * reducedRamanujan r (b : ℤ) := by
    rw [reducedRamanujan_eq_units q, reducedRamanujan_eq_units r]
    push_cast
    let F (v : (ZMod r)ˣ) := ZMod.stdAddChar ((b : ZMod r) * (v : ZMod r))
    calc
      _ = ∑ u : (ZMod q)ˣ, F (f u) := sum_congr rfl fun u _ => hPhase u
      _ = ∑ v : (ZMod r)ˣ, ∑ _ : {u // f u = v}, F v := (Fintype.sum_fiberwise' f F).symm
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro v _
        rw [sum_const, nsmul_eq_mul]
        change (Fintype.card {u // f u = v} : ℂ) * F v = (d.totient : ℂ) * F v
        rw [hFiber]
  rw [hReduced, hCoprimeEval]

private theorem norm_reducedRamanujan_nat_le_gcd (q k : ℕ) (hq : 0 < q) (hsq : Squarefree q) :
    ‖reducedRamanujan q (k : ℤ)‖ ≤ (q.gcd k : ℝ) := by
  rw [reducedRamanujan_nat_eq q k hq hsq, norm_mul, Complex.norm_natCast, Complex.norm_intCast]
  have hμ : |(ArithmeticFunction.moebius (q / q.gcd k) : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q / q.gcd k))
  calc
    _ ≤ ((q.gcd k).totient : ℝ) * 1 := mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact_mod_cast Nat.totient_le (q.gcd k)

private theorem norm_reducedRamanujan_le_natAbs (q : ℕ) (h : ℤ) (hq : 0 < q)
    (hsq : Squarefree q) (hh : h ≠ 0) : ‖reducedRamanujan q h‖ ≤ (h.natAbs : ℝ) := by
  have hNorm : ‖reducedRamanujan q h‖ = ‖reducedRamanujan q (h.natAbs : ℤ)‖ := by
    by_cases hp : 0 ≤ h
    · exact congrArg (fun k => ‖reducedRamanujan q k‖) (Int.eq_natAbs_of_nonneg hp)
    · calc
        _ = ‖reducedRamanujan q (-(h.natAbs : ℤ))‖ :=
          congrArg (fun k => ‖reducedRamanujan q k‖) (Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hp))
        _ = _ := norm_reducedRamanujan_neg q _
  rw [hNorm]
  exact (norm_reducedRamanujan_nat_le_gcd q h.natAbs hq hsq).trans
    (by exact_mod_cast Nat.gcd_le_right q (Int.natAbs_pos.mpr hh))

/-- The contribution of a single denominator to the finite center model. -/
noncomputable def mangoldtDenominatorTerm (h : ℤ) (q : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 * reducedRamanujan q (-h)

theorem mangoldtDenominatorTerm_eq_zero_of_not_squarefree (h : ℤ) {q : ℕ} (hsq : ¬ Squarefree q) :
    mangoldtDenominatorTerm h q = 0 := by
  rw [mangoldtDenominatorTerm, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  simp

theorem mangoldtDenominatorTerm_eq_of_squarefree (h : ℤ) {q : ℕ} (hsq : Squarefree q) :
    mangoldtDenominatorTerm h q =
      (((q.gcd h.natAbs).totient : ℂ) * (ArithmeticFunction.moebius (q / q.gcd h.natAbs) : ℂ)) /
        (q.totient : ℂ) ^ 2 := by
  have hq : 0 < q := Nat.pos_of_ne_zero hsq.ne_zero
  have hRam : reducedRamanujan q (-h) =
      ((q.gcd h.natAbs).totient : ℂ) * (ArithmeticFunction.moebius (q / q.gcd h.natAbs) : ℂ) := by
    by_cases hp : 0 ≤ h
    · have hk : -h = -(h.natAbs : ℤ) := congrArg Neg.neg (Int.eq_natAbs_of_nonneg hp)
      rw [hk, ← conj_reducedRamanujan, reducedRamanujan_nat_eq _ _ hq hsq,
        map_mul, map_natCast, map_intCast]
    · have hk : -h = (h.natAbs : ℤ) := by
        conv_lhs => rw [Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hp), neg_neg]
      exact (congrArg (reducedRamanujan q) hk).trans (reducedRamanujan_nat_eq _ _ hq hsq)
  have hMu : (ArithmeticFunction.moebius q : ℂ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
  rw [mangoldtDenominatorTerm, hRam, div_pow, hMu, one_div, inv_mul_eq_div]

theorem smallDenominatorMangoldtCorrelation_eq_denominator_sum (Q : ℕ) (h : ℤ) :
    smallDenominatorMangoldtCorrelation Q h = ∑ q ∈ Icc 1 Q, mangoldtDenominatorTerm h q := by
  simp only [smallDenominatorMangoldtCorrelation, finiteRationalPhaseModel, smallDenominatorModelCenters,
    Finset.sum_filter, Finset.sum_product]
  apply sum_congr rfl
  intro q hq
  have hqQ := (mem_Icc.mp hq).2
  have hCenters : (range Q).filter (fun a => a < q ∧ a.Coprime q) =
      (range q).filter (fun a => a.Coprime q) := by
    ext a
    simp only [mem_filter, mem_range]
    exact ⟨fun hx => hx.2, fun hx => ⟨hx.1.trans_le hqQ, hx⟩⟩
  rw [← sum_filter, hCenters, mangoldtDenominatorTerm, reducedRamanujan, mul_sum]
  rfl

private theorem norm_mangoldtDenominatorTerm_le (K : ℝ) (hK : 0 < K)
    (hDiv : ∀ q : ℕ, q ≠ 0 → (q.divisors.card : ℝ) ≤ K * (q : ℝ) ^ (1 / 100 : ℝ))
    (h : ℤ) (hh : h ≠ 0) (q : ℕ) (hq : 0 < q) :
    ‖mangoldtDenominatorTerm h q‖ ≤ (K ^ 2 * (h.natAbs : ℝ)) * (q : ℝ) ^ (-(99 / 50) : ℝ) := by
  by_cases hsq : Squarefree q
  · have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
    have hφLower : (q : ℝ) ^ (99 / 100 : ℝ) ≤ K * (q.totient : ℝ) := by
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hqR (1 / 100 : ℝ))
      calc
        _ = (q : ℝ) := by rw [← Real.rpow_add hqR]; norm_num
        _ ≤ (q.totient : ℝ) * (q.divisors.card : ℝ) := by exact_mod_cast le_totient_mul_divisorCard hq
        _ ≤ (q.totient : ℝ) * (K * (q : ℝ) ^ (1 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hDiv q hq.ne') hφ.le
        _ = _ := by ring
    have hRatio : 1 / (q.totient : ℝ) ≤ K * (q : ℝ) ^ (-(99 / 100) : ℝ) := by
      rw [Real.rpow_neg hqR.le, ← div_eq_mul_inv]
      exact (div_le_div_iff₀ hφ (Real.rpow_pos_of_pos hqR _)).mpr (by simpa only [one_mul] using hφLower)
    have hμ : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
    have hRam := norm_reducedRamanujan_le_natAbs q (-h) hq hsq (neg_ne_zero.mpr hh)
    rw [Int.natAbs_neg] at hRam
    rw [mangoldtDenominatorTerm, norm_mul, norm_pow, norm_div, Complex.norm_intCast, Complex.norm_natCast]
    calc
      _ ≤ (K * (q : ℝ) ^ (-(99 / 100) : ℝ)) ^ 2 * (h.natAbs : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity)
          ((div_le_div_of_nonneg_right hμ hφ.le).trans hRatio) 2) hRam (norm_nonneg _) (sq_nonneg _)
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hqR.le]
        norm_num
        ring
  · rw [mangoldtDenominatorTerm_eq_zero_of_not_squarefree h hsq, norm_zero]
    positivity

private theorem sum_Ioc_negative_rpow_le {Q₁ Q₂ : ℕ} (hQ₁ : 0 < Q₁) (hQ : Q₁ ≤ Q₂) :
    (∑ q ∈ Ioc Q₁ Q₂, (q : ℝ) ^ (-(99 / 50) : ℝ)) ≤
      (50 / 49 : ℝ) * (Q₁ : ℝ) ^ (-(49 / 50) : ℝ) := by
  have hQ₁R : (0 : ℝ) < Q₁ := Nat.cast_pos.mpr hQ₁
  have hQR : (Q₁ : ℝ) ≤ Q₂ := Nat.cast_le.mpr hQ
  have hShift : (Ico Q₁ Q₂).map ⟨Nat.succ, Nat.succ_injective⟩ = Ioc Q₁ Q₂ := by
    ext q
    simp only [mem_map, mem_Ioc, mem_Ico, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, ha, rfl⟩
      omega
    · intro hq
      exact ⟨q - 1, ⟨by omega, by omega⟩, by omega⟩
  have hAnti : AntitoneOn (fun x : ℝ => x ^ (-(99 / 50) : ℝ)) (Set.Icc (Q₁ : ℝ) Q₂) :=
    fun _ ha _ _ hab => Real.rpow_le_rpow_of_nonpos (hQ₁R.trans_le ha.1) hab (by norm_num)
  have hArg : (0 : ℝ) ∉ Set.uIcc (Q₁ : ℝ) Q₂ := by
    rw [Set.uIcc_of_le hQR]
    exact fun hz => not_le_of_gt hQ₁R hz.1
  calc
    _ = ∑ q ∈ Ico Q₁ Q₂, ((q + 1 : ℕ) : ℝ) ^ (-(99 / 50) : ℝ) := by
      rw [← hShift, sum_map]
      rfl
    _ ≤ ∫ x in (Q₁ : ℝ)..(Q₂ : ℝ), x ^ (-(99 / 50) : ℝ) := hAnti.sum_le_integral_Ico hQ
    _ = ((Q₂ : ℝ) ^ (-(49 / 50) : ℝ) - (Q₁ : ℝ) ^ (-(49 / 50) : ℝ)) / (-(49 / 50) : ℝ) := by
      rw [integral_rpow (Or.inr ⟨by norm_num, hArg⟩)]
      norm_num
    _ ≤ _ := by linarith only [Real.rpow_nonneg (Nat.cast_nonneg Q₂) (-(49 / 50) : ℝ)]

/-- Absolute convergence of denominator tails, uniformly over finite subsets.
The divisor bound used for the totient is from `DivisorGrowthOriginalSection`. -/
theorem sum_norm_mangoldtDenominatorTerm_tail_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (Q : ℕ) (h : ℤ), 0 < Q → h ≠ 0 →
      (∀ q ∈ S, Q < q) →
      (∑ q ∈ S, ‖mangoldtDenominatorTerm h q‖) ≤
        C * (h.natAbs : ℝ) * (Q : ℝ) ^ (-(49 / 50) : ℝ) := by
  obtain ⟨K, hK, hDiv⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow (ε := 1 / 100) (by norm_num)
  refine ⟨K ^ 2 * (50 / 49), by positivity, ?_⟩
  intro S Q h hQ hh hAbove
  let U := max Q (S.sup id)
  have hSub : S ⊆ Ioc Q U := fun q hq =>
    mem_Ioc.mpr ⟨hAbove q hq, (le_sup (f := id) hq).trans (le_max_right _ _)⟩
  let A := K ^ 2 * (h.natAbs : ℝ)
  calc
    _ ≤ ∑ q ∈ S, A * (q : ℝ) ^ (-(99 / 50) : ℝ) := by
      apply sum_le_sum
      intro q hq
      exact norm_mangoldtDenominatorTerm_le K hK hDiv h hh q (hQ.trans (hAbove q hq))
    _ ≤ ∑ q ∈ Ioc Q U, A * (q : ℝ) ^ (-(99 / 50) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by dsimp [A]; positivity)
    _ = A * (∑ q ∈ Ioc Q U, (q : ℝ) ^ (-(99 / 50) : ℝ)) := by
      rw [mul_sum]
    _ ≤ A * ((50 / 49) * (Q : ℝ) ^ (-(49 / 50) : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_Ioc_negative_rpow_le hQ (le_max_left _ _)) (by dsimp [A]; positivity)
    _ = _ := by dsimp [A]; ring

/-- The sharp finite cutoff difference in the actual Mangoldt-center model. -/
theorem norm_smallDenominatorMangoldtCorrelation_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q₁ Q₂ : ℕ) (h : ℤ), 0 < Q₁ → Q₁ ≤ Q₂ → h ≠ 0 →
      ‖smallDenominatorMangoldtCorrelation Q₂ h - smallDenominatorMangoldtCorrelation Q₁ h‖ ≤
        C * (h.natAbs : ℝ) * (Q₁ : ℝ) ^ (-(49 / 50) : ℝ) := by
  obtain ⟨C, hC, hTail⟩ := sum_norm_mangoldtDenominatorTerm_tail_le
  refine ⟨C, hC, ?_⟩
  intro Q₁ Q₂ h hQ₁ hQ hh
  have hSub : Icc 1 Q₁ ⊆ Icc 1 Q₂ := by
    intro q hq
    exact mem_Icc.mpr ⟨(mem_Icc.mp hq).1, (mem_Icc.mp hq).2.trans hQ⟩
  have hDiff : Icc 1 Q₂ \ Icc 1 Q₁ = Ioc Q₁ Q₂ := by
    ext q
    simp only [mem_sdiff, mem_Icc, mem_Ioc]
    omega
  rw [smallDenominatorMangoldtCorrelation_eq_denominator_sum,
    smallDenominatorMangoldtCorrelation_eq_denominator_sum, ← sum_sdiff hSub, hDiff, add_sub_cancel_right]
  exact (norm_sum_le _ _).trans (hTail _ Q₁ h hQ₁ hh (fun _ hq => (mem_Ioc.mp hq).1))

/-- At cutoff `n` and on the Fejér bandwidth `|h| ≤ n^(13/25)`, the
difference to every larger cutoff is uniformly `O(n^(-23/50))`. -/
theorem norm_smallDenominatorMangoldtCorrelation_sub_at_n_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Q : ℕ) (h : ℤ), 0 < n → n ≤ Q → h ≠ 0 →
      (h.natAbs : ℝ) ≤ (n : ℝ) ^ (13 / 25 : ℝ) →
      ‖smallDenominatorMangoldtCorrelation Q h - smallDenominatorMangoldtCorrelation n h‖ ≤
        C * (n : ℝ) ^ (-(23 / 50) : ℝ) := by
  obtain ⟨C, hC, hTail⟩ := norm_smallDenominatorMangoldtCorrelation_sub_le
  refine ⟨C, hC, ?_⟩
  intro n Q h hn hQ hh hBand
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    _ ≤ C * (h.natAbs : ℝ) * (n : ℝ) ^ (-(49 / 50) : ℝ) := hTail n Q h hn hQ hh
    _ ≤ C * (n : ℝ) ^ (13 / 25 : ℝ) * (n : ℝ) ^ (-(49 / 50) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBand hC.le) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hnR]; norm_num

/-- For shifts at most `n` in magnitude, any two cutoffs past `n^8`
give uniformly close models. -/
theorem norm_smallDenominatorMangoldtCorrelation_sub_at_pow_eight_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Q₁ Q₂ : ℕ) (h : ℤ), 0 < n → n ^ 8 ≤ Q₁ → Q₁ ≤ Q₂ →
      h ≠ 0 → h.natAbs ≤ n →
      ‖smallDenominatorMangoldtCorrelation Q₂ h - smallDenominatorMangoldtCorrelation Q₁ h‖ ≤
        C * (n : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨C, hC, hTail⟩ := norm_smallDenominatorMangoldtCorrelation_sub_le
  refine ⟨C, hC, ?_⟩
  intro n Q₁ Q₂ h hn hQ₁ hQ hh hBand
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnOne : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hQ₁Pos : 0 < Q₁ := (pow_pos hn 8).trans_le hQ₁
  have hQ₁R : (n : ℝ) ^ (8 : ℕ) ≤ (Q₁ : ℝ) := by exact_mod_cast hQ₁
  calc
    _ ≤ C * (h.natAbs : ℝ) * (Q₁ : ℝ) ^ (-(49 / 50) : ℝ) := hTail Q₁ Q₂ h hQ₁Pos hQ hh
    _ ≤ C * (n : ℝ) * ((n : ℝ) ^ (8 : ℕ)) ^ (-(49 / 50) : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hBand) hC.le)
        (Real.rpow_le_rpow_of_nonpos (pow_pos hnR 8) hQ₁R (by norm_num)) (by positivity) (by positivity)
    _ = C * (n : ℝ) ^ (-(171 / 25) : ℝ) := by
      rw [← Real.rpow_natCast_mul hnR.le, mul_assoc]
      congr 1
      calc
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((8 : ℝ) * (-(49 / 50) : ℝ)) := by
          rw [Real.rpow_one]
          norm_num
        _ = _ := by rw [← Real.rpow_add hnR]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnOne (by norm_num)) hC.le

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.norm_reducedRamanujan_nat_le_gcd
#print axioms Goldbach.PrivateResearch.mangoldtDenominatorTerm_eq_of_squarefree
#print axioms Goldbach.PrivateResearch.sum_norm_mangoldtDenominatorTerm_tail_le
#print axioms Goldbach.PrivateResearch.norm_smallDenominatorMangoldtCorrelation_sub_le
#print axioms Goldbach.PrivateResearch.norm_smallDenominatorMangoldtCorrelation_sub_at_n_le
#print axioms Goldbach.PrivateResearch.norm_smallDenominatorMangoldtCorrelation_sub_at_pow_eight_le
