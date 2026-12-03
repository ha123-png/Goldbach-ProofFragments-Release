import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.GaussSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset

namespace Goldbach.PrivateResearch

/-- At a level divisible by sixteen, translation by half the modulus is
multiplication by a unit square. A real character's Gauss coefficient vanishes. -/
theorem gaussSum_stdAddChar_eq_zero_of_quadratic_mul_sixteen {k : ℕ} [NeZero (16*k)]
    (χ : MulChar (ZMod (16*k)) ℂ) (hχ : χ.IsQuadratic) :
    gaussSum χ ZMod.stdAddChar = 0 := by
  let R := ZMod (16*k)
  have hk : 0 < k := by have h := NeZero.pos (16*k); omega
  have hmod := ZMod.natCast_self (16*k)
  push_cast at hmod
  let t : R := 8*(k:R)
  let z : R := 1+4*(k:R)
  have ht₂ : t+t = 0 := by
    calc
      _ = (16:R)*(k:R) := by dsimp [t]; ring
      _ = _ := hmod
  have hz₂ : z^2 = 1+t := by
    calc
      _ = 1+t+(16:R)*(k:R)*(k:R) := by dsimp [z,t]; ring
      _ = _ := by simp only [hmod,zero_mul,add_zero]
  have hz₄ : z^4 = 1 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,hz₂]
    calc
      _ = (1:R)+(16:R)*(k:R)*(1+4*(k:R)) := by dsimp [t]; ring
      _ = _ := by simp only [hmod,zero_mul,add_zero]
  have hzU : IsUnit z := by
    apply (isUnit_pow_iff (by decide : (4:ℕ) ≠ 0)).mp
    rw [hz₄]
    exact isUnit_one
  let u : Rˣ := hzU.unit^2
  have hu : (u:R) = 1+t := by
    change (↑(hzU.unit^2):R) = 1+t
    rw [Units.val_pow_eq_pow_val,hzU.unit_spec,hz₂]
  have hχu : χ (u:R) = 1 := by
    change χ (↑(hzU.unit^2):R) = 1
    rw [Units.val_pow_eq_pow_val,hzU.unit_spec,map_pow]
    rcases hχ z with h | h | h
    · exact False.elim ((hzU.map χ).ne_zero h)
    · rw [h,one_pow]
    · rw [h]; norm_num
  have ht₀ : t ≠ 0 := by
    have htCast : (↑(8*k:ℕ):R) = t := by dsimp [t]; push_cast; rfl
    intro h
    have hv := congrArg (fun a : R => a.val) (htCast.trans h)
    rw [ZMod.val_natCast_of_lt (by omega : 8*k < 16*k),ZMod.val_zero] at hv
    omega
  have hψ₂ : (ZMod.stdAddChar t)^2 = 1 := by
    rw [pow_two,← AddChar.map_add_eq_mul,ht₂,AddChar.map_zero_eq_one]
  have hψ : ZMod.stdAddChar t = -1 := (sq_eq_one_iff.mp hψ₂).resolve_left (by
    intro h
    apply ht₀
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_zero_eq_one]
    exact h)
  have htranslate (x : R) (hx : IsUnit x) : (u:R)*x = x+t := by
    have hxc : IsUnit (x.val:R) := by rwa [ZMod.natCast_zmod_val]
    have hc := (ZMod.isUnit_iff_coprime x.val (16*k)).mp hxc
    obtain ⟨j,hj⟩ := (hc.of_dvd_right (by omega : 2 ∣ 16*k)).odd_of_right
    have hxj : x = 2*(j:R)+1 := by
      nth_rw 1 [← ZMod.natCast_zmod_val x]
      rw [hj]
      push_cast
      ring
    calc
      _ = x+t+(16:R)*(k:R)*(j:R) := by rw [hu,hxj]; dsimp [t]; ring
      _ = _ := by simp only [hmod,zero_mul,add_zero]
  have hn : gaussSum χ ((ZMod.stdAddChar : AddChar R ℂ).mulShift u) =
      -gaussSum χ (ZMod.stdAddChar : AddChar R ℂ) := by
    unfold gaussSum
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : IsUnit x
    · rw [AddChar.mulShift_apply,htranslate x hx,AddChar.map_add_eq_mul,hψ]
      ring
    · rw [MulChar.map_nonunit χ hx,zero_mul,zero_mul,neg_zero]
  have h := gaussSum_mulShift χ (ZMod.stdAddChar : AddChar R ℂ) u
  rw [hχu,one_mul,hn] at h
  linear_combination -h/2

/-- The range of exponents and the cofactor bound suffice to count the
denominators. The cofactor need not be restricted by parity here. -/
theorem card_power_two_mul_family_le (N D : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q ≤ N ∧ ∃ v d : ℕ, 0 < d ∧ d ≤ D ∧ q = 2^v*d) :
    Q.card ≤ (Nat.log 2 N+1)*D := by
  let A := (range (Nat.log 2 N+1)).product (Icc 1 D)
  let f (x : ℕ × ℕ) := 2^x.1*x.2
  have hSub : Q ⊆ A.image f := by
    intro q hq
    obtain ⟨hqN,v,d,hd,hD,rfl⟩ := hQ q hq
    have hPow : 2^v ≤ N := (Nat.le_mul_of_pos_right (2^v) hd).trans hqN
    have hv : v ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) hPow
    exact mem_image.mpr ⟨(v,d),mem_product.mpr
      ⟨mem_range.mpr (by omega),mem_Icc.mpr ⟨hd,hD⟩⟩,rfl⟩
  calc
    _ ≤ (A.image f).card := card_le_card hSub
    _ ≤ A.card := card_image_le
    _ = _ := by simp [A,Nat.card_Icc]

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.gaussSum_stdAddChar_eq_zero_of_quadratic_mul_sixteen
#print axioms Goldbach.PrivateResearch.card_power_two_mul_family_le
