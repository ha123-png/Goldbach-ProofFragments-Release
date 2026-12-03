import FejerShiftMeanSquare
import FejerCountPerturbation

open Filter Finset MeasureTheory

namespace Goldbach.PrivateResearch

/-- Keeping the precise mesh size and the Parseval energy of the selected
grid gives a smaller total absolute Fourier mass than the pointwise bound. -/
theorem packet_fejer_moment_absolute_mass_le {n : ℕ} (hn : 1 ≤ n)
    (J : Finset ℕ) (hJ : J ⊆ range (packetFejerMesh n)) (S : Finset ℤ) :
    let M := packetFejerMesh n
    let B : ℤ := 64*((M:ℤ)-1)
    let w := shiftedFejerPowerSum M J 64
    (∫ t in (0:ℝ)..1, w t) ≤ 2*(n:ℝ)^(-(3/25):ℝ) → S ⊆ Icc (-B) B →
    (∑ h ∈ S, ‖intervalWeightFourierMoment w h‖) ≤ 17*(n:ℝ)^(39/200:ℝ) := by
  intro M B w hMean hS
  let x : ℝ := n
  let m := intervalWeightFourierMoment w
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hn
  have hx := zero_lt_one.trans_le hx1
  have hB0 : 0 ≤ B := by have hm := packetFejerMesh_pos n; dsimp [B,M]; omega
  have hBr : (B:ℝ) ≤ 64*x^(51/100:ℝ) := by
    simp only [B,M,packetFejerMesh,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Int.cast_mul,
      Int.cast_ofNat,Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  have hCountInt := Int.card_Icc_of_le (-B) B (by omega)
  have hCount : ((Icc (-B) B).card:ℝ) = (B:ℝ)+1-(-(B:ℝ)) := by exact_mod_cast hCountInt
  have hc : (S.card:ℝ) ≤ 129*x^(51/100:ℝ) := by
    have h := (Nat.cast_le.mpr (card_le_card hS) : (S.card:ℝ) ≤ ((Icc (-B) B).card:ℝ))
    have h1 := Real.one_le_rpow hx1 (by norm_num : (0:ℝ)≤51/100)
    linarith only [h,hCount,hBr,h1]
  have hP : (∑ h ∈ S, ‖m h‖^2) ≤ 2*x^(-(3/25):ℝ) := calc
    _ ≤ ∑ h ∈ Icc (-B) B, ‖m h‖^2 := sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := (fejer_moment_sq_sum_le_mean (packetFejerMesh_pos n) J hJ).trans hMean
  have hSq : (∑ h ∈ S, ‖m h‖)^2 ≤ (17*x^(39/200:ℝ))^2 := calc
    _ ≤ (S.card:ℝ) * (∑ h ∈ S, ‖m h‖^2) := by
      simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun h => ‖m h‖)
    _ ≤ (129*x^(51/100:ℝ))*(2*x^(-(3/25):ℝ)) :=
      mul_le_mul hc hP (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = 258*x^((39/200:ℝ)*2) := by
      rw [show (39/200:ℝ)*2=51/100 + (-(3/25)) by norm_num,Real.rpow_add hx]; ring
    _ ≤ _ := by
      rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast hx.le,mul_pow]
      nlinarith only [sq_nonneg (x^(39/200:ℝ))]
  exact (sq_le_sq₀ (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).mp hSq

theorem eventually_packet_count_perturbation_le {K γ ε : ℝ}
    (hK : 0 < K) (hγ : γ < 161/200) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℕ) (S : Finset ℤ) (E : ℤ → ℂ),
      let M := packetFejerMesh n
      let B : ℤ := 64*((M:ℤ)-1)
      let w := shiftedFejerPowerSum M J 64
      J ⊆ range M → (∫ t in (0:ℝ)..1, w t) ≤ 2*(n:ℝ)^(-(3/25):ℝ) →
      S ⊆ Icc (-B) B → (∀ h ∈ S, ‖E h‖ ≤ K*(n:ℝ)^γ) →
      (∑ h ∈ S, ‖intervalWeightFourierMoment w h * E h‖) ≤ ε*n/(1+Real.log n)^2 := by
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_const_rpow_le_log_budget
    (K:=17*K) (β:=39/200+γ) (by positivity) (by linarith only [hγ]) hε]
    with n hn hPay J S E M B w hJ hMean hS hE
  let m := intervalWeightFourierMoment w
  have hx : (0:ℝ) < n := Nat.cast_pos.mpr hn
  calc
    _ ≤ ∑ h ∈ S, ‖m h‖*(K*(n:ℝ)^γ) := sum_le_sum fun h hh => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hE h hh) (norm_nonneg _)
    _ = (∑ h ∈ S, ‖m h‖)*(K*(n:ℝ)^γ) := (sum_mul ..).symm
    _ ≤ (17*(n:ℝ)^(39/200:ℝ))*(K*(n:ℝ)^γ) :=
      mul_le_mul_of_nonneg_right (packet_fejer_moment_absolute_mass_le hn J hJ S hMean hS) (by positivity)
    _ = (17*K)*(n:ℝ)^(39/200+γ) := by rw [Real.rpow_add hx]; ring
    _ ≤ _ := hPay

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.packet_fejer_moment_absolute_mass_le
#print axioms Goldbach.PrivateResearch.eventually_packet_count_perturbation_le
