import TightHighpassSparseDeletion

open Filter Finset

namespace Goldbach.PrivateResearch.FrozenFarey

/-- A single norm bound covers the complete deviation and any local probability difference. -/
private theorem eventually_lag_uniform_bounds {ι : Type*} :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ (b : Bool) (I : Finset ι) (κ : ι → ℝ)
      (shift : ι → ℤ), (∀ v ∈ I, 0≤κ v) → (∑ v ∈ I, κ v) = 1 → ∀ h : ℤ,
        |tightExtendedPrimeDifferenceDeviation n b h| ≤ C*n*(conductorLogScale n:ℝ)^2 ∧
        |tightHighpassPrimeDifferenceDeviation n b I κ shift h| ≤ C*n*(conductorLogScale n:ℝ)^2 := by
  obtain ⟨A,hA,hE⟩ := eventually_abs_tightExtendedPrimeDifferenceDeviation_le
  refine ⟨2*A,by positivity,?_⟩
  filter_upwards [hE] with n hn
  intro b I κ shift hk h1 h
  let M := A*n*(conductorLogScale n:ℝ)^2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hm : |∑ v ∈ I, κ v*tightExtendedPrimeDifferenceDeviation n b (h-shift v)| ≤ M := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ v ∈ I, κ v*M := by
        apply sum_le_sum
        intro v hv
        rw [abs_mul,abs_of_nonneg (hk v hv)]
        exact mul_le_mul_of_nonneg_left (hn b _) (hk v hv)
      _ = _ := by rw [← sum_mul,h1,one_mul]
  have both := (abs_sub _ _).trans (add_le_add (hn b h) hm)
  unfold tightHighpassPrimeDifferenceDeviation
  dsimp only [M] at *
  constructor <;> linarith only [hn b h,both,hM]

/-- Applies pointwise to any geometric kernel on the named outputs. The
kernel may depend on scale, or even be selected after the set of lags. -/
theorem eventually_geometricSparsePrimeDeviation_le {ι : Type*} {γ β ε : ℝ}
    (hgap : γ<β) {A : ℝ} (hA : 0≤A) (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (D : Finset ℤ) (K : ℤ → ℝ),
      (D.card:ℝ) ≤ (n:ℝ)^γ → (∀ h ∈ D, |K h| ≤ A*(n:ℝ)^(-β)) →
      ∀ (b : Bool) (I : Finset ι) (κ : ι → ℝ) (shift : ι → ℤ),
        (∀ v ∈ I, 0≤κ v) → (∑ v ∈ I, κ v) = 1 →
      (∑ h ∈ D, |tightExtendedPrimeDifferenceDeviation n b h * K h|) ≤ ε*n ∧
      (∑ h ∈ D, |tightHighpassPrimeDifferenceDeviation n b I κ shift h * K h|) ≤ ε*n := by
  obtain ⟨C,hC,hE⟩ := eventually_lag_uniform_bounds (ι:=ι)
  let δ := (β-γ)/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hG := ((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C*A/ε)
  filter_upwards [hE,hG,eventually_ge_atTop (1:ℕ),eventually_tightConductorLog_pow_le 2 hδ]
    with n hn hG hn₁ hT
  intro D K hD hK b I κ shift hk h1
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₁
  let T := (conductorLogScale n:ℝ)
  have pay (X : ℤ → ℝ) (hX : ∀ h : ℤ, |X h| ≤ C*n*T^2) :
      (∑ h ∈ D, |X h*K h|) ≤ ε*n := by
    calc
      _ ≤ ∑ _h ∈ D, (C*n*T^2)*(A*(n:ℝ)^(-β)) := by
        apply sum_le_sum
        intro h hh
        rw [abs_mul]
        exact mul_le_mul (hX h) (hK h hh) (abs_nonneg _) (by positivity)
      _ = (C*A*n)*((D.card:ℝ)*T^2*(n:ℝ)^(-β)) := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ (C*A*n)*((n:ℝ)^γ*(n:ℝ)^δ*(n:ℝ)^(-β)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul hD hT (sq_nonneg _) (Real.rpow_nonneg hnR.le _))
          (Real.rpow_nonneg hnR.le _)
      _ = (C*A*n)*(n:ℝ)^(-δ) := by
        rw [← Real.rpow_add hnR,← Real.rpow_add hnR,show γ+δ+ -β = -δ by dsimp [δ]; ring]
      _ ≤ ε*n := by
        have hr := (div_le_iff₀ he).mp hG
        change C*A ≤ (n:ℝ)^δ*ε at hr
        rw [Real.rpow_neg hnR.le,← div_eq_mul_inv]
        apply (div_le_iff₀ (Real.rpow_pos_of_pos hnR _)).mpr
        calc
          _ ≤ ((n:ℝ)^δ*ε)*n := mul_le_mul_of_nonneg_right hr hnR.le
          _ = _ := by ring
  exact ⟨pay _ (fun h => (hn b I κ shift hk h1 h).1),pay _ (fun h => (hn b I κ shift hk h1 h).2)⟩

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_geometricSparsePrimeDeviation_le
