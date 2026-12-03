import ShiftedPacketGrid
import SharpPolynomialParseval
import DivisorGrowthOriginalSection
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open Filter Finset MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace Goldbach.PrivateResearch

open ImprovedPacketTail (length packet)

private theorem sum_range_twice (f : ℕ → ℝ) (r : ℕ) :
    (∑ a ∈ range (2*r), f a) =
      (∑ a ∈ range r, f (2*a)) + (∑ a ∈ range r, f (2*a+1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r+1) = 2*r+1+1 by omega, sum_range_succ, sum_range_succ, ih]
    simp only [sum_range_succ]
    ring

private theorem odd_grid_count_le {n r : ℕ} (hr : 2^48 ≤ r) (hrn : r ≤ n)
    (hc : r.Coprime 2) (w : ℝ → ℝ) (hw : ∀ t, w t ≤ 1)
    (hlow : ∀ t, packet (length n) t ≤ (length n:ℝ)/2-2 → w t ≤ 0) (β : ℝ) :
    (∑ a ∈ range r, w ((a:ℝ)/r+β)) ≤
      24 * Real.exp 1 * (r:ℝ) ^ (1-1/12000 : ℝ) := by
  let d := Nat.log 2 r
  let j := d/48
  have hr0 : 0 < r := by omega
  have hrR : 0 < (r:ℝ) := Nat.cast_pos.mpr hr0
  have hd : 48 ≤ d := Nat.le_log_of_pow_le (by decide) hr
  have hj : 0 < j := by dsimp [j]; omega
  have hdN : d ≤ Nat.log 2 n := Nat.log_mono_right hrn
  have hm : 24*j ≤ length n := by
    dsimp only [j,length]
    omega
  have hs : 24 ≤ length n/j := (Nat.le_div_iff_mul_le hj).mpr hm
  have hscale : 16 * (2:ℝ)^j ≤ r := by
    have hjd : 4+j ≤ d := by dsimp [j]; omega
    calc
      _ = (2:ℝ)^(4+j) := by rw [pow_add]; norm_num
      _ ≤ (2:ℝ)^d := pow_le_pow_right₀ (by norm_num) hjd
      _ ≤ _ := by exact_mod_cast Nat.pow_log_le_self 2 hr0.ne'
  have hRpow : (r:ℝ) < (2:ℝ)^(d+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
  have hdR : ((d:ℝ)+1) ≤ 48*(j:ℝ)+48 := by
    have h : d+1 ≤ 48*j+48 := by dsimp [j]; omega
    exact_mod_cast h
  have hlog : Real.log (r:ℝ) ≤ 48*(j:ℝ)+48 := by
    have hlog2 : Real.log (2:ℝ) ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    calc
      _ ≤ Real.log ((2:ℝ)^(d+1)) := Real.log_le_log hrR hRpow.le
      _ = ((d:ℝ)+1)*Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ ((d:ℝ)+1)*1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ ≤ _ := by linarith only [hdR]
  have he : Real.exp (3/50-(j:ℝ)/250) ≤
      Real.exp 1 * (r:ℝ)^(-(1/12000):ℝ) := by
    rw [Real.rpow_def_of_pos hrR, ← Real.exp_add, Real.exp_le_exp]
    linarith only [hlog]
  have hg := odd_shifted_packet_grid_average_le hr0 hc hj hs hscale β le_rfl w hw hlow
  calc
    _ ≤ (0 + 24 * Real.exp (3/50-(j:ℝ)/250)) * r := (div_le_iff₀ hrR).mp hg
    _ ≤ (24 * (Real.exp 1 * (r:ℝ)^(-(1/12000):ℝ))) * r := by
      rw [zero_add]
      gcongr
    _ = (24 * Real.exp 1) * ((r:ℝ)^(-(1/12000):ℝ) * r) := by ring
    _ = _ := by
      congr 1
      calc
        _ = (r:ℝ)^(-(1/12000):ℝ) * (r:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hrR]; congr 1; ring

private theorem sum_range_cofactor_grid (f : ℕ → ℝ) (b r : ℕ) :
    (∑ a ∈ range (b*r), f a) = ∑ u ∈ range r, ∑ i ∈ range b, f (b*u+i) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- A bound uniform in the shift on the smaller grid transfers with the same
normalized constant to every positive cofactor. -/
theorem shifted_grid_count_le_of_cofactor {b r : ℕ} (hb : 0 < b) (hr : 0 < r)
    (w : ℝ → ℝ) {C : ℝ}
    (hcount : ∀ β, (∑ a ∈ range r, w ((a:ℝ)/r+β)) ≤ (r:ℝ)*C) (β : ℝ) :
    (∑ a ∈ range (b*r), w ((a:ℝ)/(↑(b*r:ℕ):ℝ)+β)) ≤ (↑(b*r:ℕ):ℝ)*C := by
  have hbR : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have hrR : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have he (u i : ℕ) : (↑(b*u+i:ℕ):ℝ)/(↑(b*r:ℕ):ℝ)+β =
      (u:ℝ)/r+(β+(i:ℝ)/(↑(b*r:ℕ):ℝ)) := by
    push_cast
    field_simp [hbR.ne',hrR.ne']
    ring
  rw [sum_range_cofactor_grid,sum_comm (s:=range r) (t:=range b)]
  simp_rw [he]
  calc
    _ ≤ ∑ _i ∈ range b, (r:ℝ)*C := sum_le_sum (fun i _ => hcount (β+(i:ℝ)/(↑(b*r:ℕ):ℝ)))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]; ring

/-- The shifted packet bound uses the odd factor, with no squarefreeness requirement
on the full grid. Each cofactor residue contributes its own shifted odd grid. -/
theorem shifted_packet_grid_count_le_of_odd_factor {n b r : ℕ}
    (hb : 0 < b) (hr : 2^48 ≤ r) (hrn : r ≤ n) (hc : r.Coprime 2)
    (w : ℝ → ℝ) (hw : ∀ t, w t ≤ 1)
    (hlow : ∀ t, packet (length n) t ≤ (length n:ℝ)/2-2 → w t ≤ 0) (β : ℝ) :
    (∑ a ∈ range (b*r), w ((a:ℝ)/(↑(b*r:ℕ):ℝ)+β)) ≤
      24 * Real.exp 1 * (↑(b*r:ℕ):ℝ) * (r:ℝ)^(-(1/12000):ℝ) := by
  have hr0 : 0 < r := by omega
  have hrR : 0 < (r:ℝ) := Nat.cast_pos.mpr hr0
  have hcount (s : ℝ) :
      (∑ a ∈ range r, w ((a:ℝ)/r+s)) ≤
        (r:ℝ)*(24*Real.exp 1*(r:ℝ)^(-(1/12000):ℝ)) := by
    have hp : (r:ℝ)^(1-1/12000:ℝ) = (r:ℝ)*(r:ℝ)^(-(1/12000):ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hrR, Real.rpow_one]
    calc
      _ ≤ _ := odd_grid_count_le hr hrn hc w hw hlow s
      _ = _ := by rw [hp]; ring
  calc
    _ ≤ _ := shifted_grid_count_le_of_cofactor hb hr0 w hcount β
    _ = _ := by ring

/-- The full shifted grid bound for squarefree denominators, including the even case. -/
theorem squarefree_shifted_packet_grid_count_le {n q : ℕ} (hq : 2^49 ≤ q)
    (hqn : q ≤ n) (hsq : Squarefree q) (w : ℝ → ℝ) (hw : ∀ t, w t ≤ 1)
    (hlow : ∀ t, packet (length n) t ≤ (length n:ℝ)/2-2 → w t ≤ 0) (β : ℝ) :
    (∑ a ∈ range q, w ((a:ℝ)/q+β)) ≤
      48 * Real.exp 1 * (q:ℝ) ^ (1-1/12000 : ℝ) := by
  by_cases hc : q.Coprime 2
  · have h := odd_grid_count_le (by omega : 2^48 ≤ q) hqn hc w hw hlow β
    have hz : 0 ≤ Real.exp 1 * (q:ℝ)^(1-1/12000:ℝ) := by positivity
    linarith only [h,hz]
  have hdvd : 2 ∣ q := by
    by_contra hn
    exact hc ((Nat.prime_two.coprime_iff_not_dvd.mpr hn).symm)
  obtain ⟨r, rfl⟩ := hdvd
  have hr : 2^48 ≤ r := by omega
  have hrn : r ≤ n := by omega
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have hrc : r.Coprime 2 := (Nat.coprime_of_squarefree_mul hsq).symm
  have hEven (a : ℕ) : ((2*a:ℕ):ℝ)/(↑(2*r:ℕ):ℝ)+β = (a:ℝ)/r+β := by
    push_cast
    field_simp [hr0.ne']
  have hOdd (a : ℕ) : ((2*a+1:ℕ):ℝ)/(↑(2*r:ℕ):ℝ)+β =
      (a:ℝ)/r+(β+1/(↑(2*r:ℕ):ℝ)) := by
    push_cast
    field_simp [hr0.ne']
    ring
  rw [sum_range_twice]
  simp_rw [hEven,hOdd]
  have he := odd_grid_count_le hr hrn hrc w hw hlow β
  have ho := odd_grid_count_le hr hrn hrc w hw hlow (β+1/(↑(2*r:ℕ):ℝ))
  have hp : (r:ℝ)^(1-1/12000:ℝ) ≤ (↑(2*r:ℕ):ℝ)^(1-1/12000:ℝ) :=
    Real.rpow_le_rpow hr0.le (Nat.cast_le.mpr (by omega)) (by norm_num)
  linarith only [he,ho,mul_le_mul_of_nonneg_left hp (show 0 ≤ 48*Real.exp 1 by positivity)]

/-- The geometric phase sum on the actual set of retained indices. -/
noncomputable def ramanujanPhaseSum (s : Finset ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ s, Complex.exp (((2 * Real.pi * ((k:ℝ)*β) : ℝ) : ℂ) * Complex.I)

/-- Ramanujan main term at each reduced numerator with denominator `q`. -/
noncomputable def shiftedRamanujanModel (s : Finset ℕ) (q : ℕ) (β : ℝ) : ℂ :=
  (μ q : ℂ) / (q.totient:ℂ) * ramanujanPhaseSum s β

/-- Weighted model energy on a common displacement interval for the numerators in `A`. -/
noncomputable def shiftedRamanujanModelArcEnergy (s A : Finset ℕ) (q : ℕ)
    (w : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ β in -ρ..ρ, (∑ a ∈ A, w ((a:ℝ)/q+β)) * ‖shiftedRamanujanModel s q β‖^2

private theorem ramanujan_phase_energy_periodic (s : Finset ℕ) :
    Function.Periodic (fun β => ‖ramanujanPhaseSum s β‖^2) 1 := by
  intro β
  change ‖ramanujanPhaseSum s (β+1)‖^2 = ‖ramanujanPhaseSum s β‖^2
  suffices h : ramanujanPhaseSum s (β+1) = ramanujanPhaseSum s β by rw [h]
  apply sum_congr rfl
  intro k _
  have he : (((2 * Real.pi * ((k:ℝ)*(β+1)) : ℝ):ℂ) * Complex.I) =
      (((2 * Real.pi * ((k:ℝ)*β) : ℝ):ℂ) * Complex.I) +
        (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private theorem ramanujan_phase_energy_integral (s : Finset ℕ) :
    (∫ β in (-(1/2):ℝ)..1/2, ‖ramanujanPhaseSum s β‖^2) = s.card := by
  have h := (ramanujan_phase_energy_periodic s).intervalIntegral_add_eq (-(1/2)) 0
  rw [show (-(1/2):ℝ)+1 = 1/2 by norm_num, zero_add] at h
  rw [h]
  simpa [ramanujanPhaseSum] using finite_polynomial_parseval s (fun _ => (1:ℂ))

private theorem ramanujan_q_le_totient_mul_card {q : ℕ} :
    q ≤ q.totient * q.divisors.card := by
  calc
    _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _d ∈ q.divisors, q.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd)))
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

private theorem shifted_ramanujan_model_integrand_le {n q : ℕ} (hq : 2^49 ≤ q)
    (hqn : q ≤ n) {D : ℝ} (hD : 0 < D)
    (hdiv : (q.divisors.card:ℝ) ≤ D * (q:ℝ)^(1/48000:ℝ))
    (s A : Finset ℕ) (hA : A ⊆ range q) (w : ℝ → ℝ)
    (hw₀ : ∀ t, 0 ≤ w t) (hw₁ : ∀ t, w t ≤ 1)
    (hlow : ∀ t, packet (length n) t ≤ (length n:ℝ)/2-2 → w t ≤ 0) (β : ℝ) :
    (∑ a ∈ A, w ((a:ℝ)/q+β)) * ‖shiftedRamanujanModel s q β‖^2 ≤
      (48 * Real.exp 1 * D^2 * (q:ℝ)^(-1-1/24000:ℝ)) * ‖ramanujanPhaseSum s β‖^2 := by
  by_cases hsq : Squarefree q
  · have hq0 : 0 < q := by omega
    have hqR : 0 < (q:ℝ) := Nat.cast_pos.mpr hq0
    have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
    have hqφ : ‖(μ q : ℂ)‖ / (q.totient:ℝ) ≤ D * (q:ℝ)^(1/48000:ℝ) / q := by
      have hMu : ‖(μ q : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=q)
      calc
        _ ≤ 1 / (q.totient:ℝ) := div_le_div_of_nonneg_right hMu hφ.le
        _ ≤ (q.divisors.card:ℝ) / q := by
          apply (div_le_div_iff₀ hφ hqR).mpr
          rw [one_mul, mul_comm]
          exact_mod_cast ramanujan_q_le_totient_mul_card (q:=q)
        _ ≤ _ := div_le_div_of_nonneg_right hdiv hqR.le
    have hAcount := (sum_le_sum_of_subset_of_nonneg hA (fun a _ _ => hw₀ _)).trans
      (squarefree_shifted_packet_grid_count_le hq hqn hsq w hw₁ hlow β)
    have hModel : ‖shiftedRamanujanModel s q β‖^2 ≤
        (D * (q:ℝ)^(1/48000:ℝ) / (q:ℝ))^2 * ‖ramanujanPhaseSum s β‖^2 := by
      rw [shiftedRamanujanModel,norm_mul,norm_div,Complex.norm_natCast,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hqφ 2) (by positivity)
    have hrpow : (q:ℝ)^(1-1/12000:ℝ) * ((q:ℝ)^(1/48000:ℝ) / q)^2 =
        (q:ℝ)^(-1-1/24000:ℝ) := by
      rw [← Real.rpow_sub_one hqR.ne', ← Real.rpow_mul_natCast hqR.le, ← Real.rpow_add hqR]
      norm_num
    calc
      _ ≤ (48*Real.exp 1*(q:ℝ)^(1-1/12000:ℝ)) *
          ((D*(q:ℝ)^(1/48000:ℝ)/q)^2 * ‖ramanujanPhaseSum s β‖^2) :=
        mul_le_mul hAcount hModel (by positivity) (by positivity)
      _ = (48*Real.exp 1*D^2) * ((q:ℝ)^(1-1/12000:ℝ) * ((q:ℝ)^(1/48000:ℝ)/q)^2) *
          ‖ramanujanPhaseSum s β‖^2 := by ring
      _ = _ := by rw [hrpow]
  · rw [shiftedRamanujanModel, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp only [Int.cast_zero, zero_div, zero_mul, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero]
    positivity

/-- Exact Parseval bounds each denominator without loss from the width of the arcs. -/
theorem shifted_ramanujan_model_arc_energy_le {n q : ℕ} (hq : 2^49 ≤ q)
    (hqn : q ≤ n) {D : ℝ} (hD : 0 < D)
    (hdiv : (q.divisors.card:ℝ) ≤ D * (q:ℝ)^(1/48000:ℝ))
    (s A : Finset ℕ) (hA : A ⊆ range q) (w : ℝ → ℝ) (hw : Measurable w)
    (hw₀ : ∀ t, 0 ≤ w t) (hw₁ : ∀ t, w t ≤ 1)
    (hlow : ∀ t, packet (length n) t ≤ (length n:ℝ)/2-2 → w t ≤ 0)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1/2) :
    shiftedRamanujanModelArcEnergy s A q w ρ ≤
      (48 * Real.exp 1 * D^2 * (q:ℝ)^(-1-1/24000:ℝ)) * s.card := by
  let K := 48 * Real.exp 1 * D^2 * (q:ℝ)^(-1-1/24000:ℝ)
  let F β := (∑ a ∈ A, w ((a:ℝ)/q+β)) * ‖shiftedRamanujanModel s q β‖^2
  let G β := K * ‖ramanujanPhaseSum s β‖^2
  have hF : Measurable F := by dsimp [F,shiftedRamanujanModel,ramanujanPhaseSum]; fun_prop
  have hG : Continuous G := by dsimp [G,ramanujanPhaseSum]; fun_prop
  have hG₀ (β : ℝ) : 0 ≤ G β := by dsimp only [G,K]; positivity
  have hle (β : ℝ) : F β ≤ G β :=
    shifted_ramanujan_model_integrand_le hq hqn hD hdiv s A hA w hw₀ hw₁ hlow β
  have hFi : IntervalIntegrable F volume (-ρ) ρ :=
    (hG.intervalIntegrable _ _).mono_fun' hF.aestronglyMeasurable <|
      Filter.Eventually.of_forall (fun β => by
        have h₀ : 0 ≤ F β := mul_nonneg (sum_nonneg (fun a _ => hw₀ _)) (sq_nonneg _)
        change ‖F β‖ ≤ G β
        rw [Real.norm_of_nonneg h₀]
        exact hle β)
  change (∫ β in -ρ..ρ, F β) ≤ K*s.card
  calc
    _ ≤ ∫ β in -ρ..ρ, G β :=
      intervalIntegral.integral_mono (by linarith) hFi (hG.intervalIntegrable _ _) hle
    _ ≤ ∫ β in (-(1/2):ℝ)..1/2, G β :=
      intervalIntegral.integral_mono_interval (by linarith) (by linarith) hρ₁
        (Eventually.of_forall hG₀) (hG.intervalIntegrable _ _)
    _ = _ := by dsimp only [G]; rw [intervalIntegral.integral_const_mul, ramanujan_phase_energy_integral]

/-- The total model budget for all denominators strictly above a positive cutoff. -/
theorem shifted_ramanujan_model_tail_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {n R Q : ℕ}, 2^49 ≤ R → Q ≤ n →
      ∀ (s : Finset ℕ), s ⊆ range (n+1) →
      ∀ (A : ℕ → Finset ℕ), (∀ q, A q ⊆ range q) →
      ∀ (w : ℝ → ℝ), Measurable w → (∀ t, 0 ≤ w t) → (∀ t, w t ≤ 1) →
        (∀ t, packet (length n) t ≤ (length n:ℝ)/2-2 → w t ≤ 0) →
      ∀ (ρ : ℕ → ℝ), (∀ q, 0 ≤ ρ q) → (∀ q, ρ q ≤ 1/2) →
      (∑ q ∈ Ioc R Q, shiftedRamanujanModelArcEnergy s (A q) q w (ρ q)) ≤
        C * ((n:ℝ)+1) * (R:ℝ)^(-(1/24000):ℝ) := by
  obtain ⟨D,hD,hDiv⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow
    (ε:=1/48000) (by norm_num)
  let K := 48*Real.exp 1*D^2
  refine ⟨K*24000, by dsimp [K]; positivity, ?_⟩
  intro n R Q hR hQ s hs A hA w hw hw₀ hw₁ hlow ρ hρ₀ hρ₁
  have hR₀ : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let p : ℝ := -1-1/24000
  have hp : p < -1 := by dsimp [p]; norm_num
  have hCard : (s.card:ℝ) ≤ (n:ℝ)+1 := by
    have h := card_le_card hs
    rw [card_range] at h
    exact_mod_cast h
  have hsum : (∑ q ∈ Ioc R Q, (q:ℝ)^p) ≤ 24000*(R:ℝ)^(-(1/24000):ℝ) := by
    have heq : (∑ q ∈ Ico R Q, ((q+1:ℕ):ℝ)^p) = ∑ q ∈ Ioc R Q, (q:ℝ)^p := by
      apply sum_nbij (fun q => q+1)
      · intro q hq
        simp only [mem_Ico] at hq
        simp only [mem_Ioc]
        omega
      · intro a _ b _ h
        change a+1=b+1 at h
        omega
      · intro b hb
        change b ∈ Ioc R Q at hb
        simp only [mem_Ioc] at hb
        refine ⟨b-1, ?_, ?_⟩
        · change b-1 ∈ Ico R Q
          simp only [mem_Ico]
          omega
        · change b-1+1=b
          omega
      · intro q _
        rfl
    rw [← heq]
    have hAnti : AntitoneOn (fun x : ℝ => x^p) (Set.Icc (R:ℝ) (Q:ℝ)) := by
      intro x hx y _ hxy
      exact Real.rpow_le_rpow_of_nonpos (hR₀.trans_le hx.1) hxy (by linarith)
    calc
      _ ≤ ∫ x in Set.Ioi (R:ℝ), x^p :=
        hAnti.sum_Ico_le_integral (integrableOn_Ioi_rpow_of_lt hp hR₀)
          (fun x hx => Real.rpow_nonneg (hR₀.le.trans (le_of_lt hx)) _)
      _ = _ := by rw [integral_Ioi_rpow_of_lt hp hR₀]; dsimp [p]; ring_nf
  calc
    _ ≤ ∑ q ∈ Ioc R Q, (K*(q:ℝ)^p)*((n:ℝ)+1) := by
      apply sum_le_sum
      intro q hq
      rw [mem_Ioc] at hq
      have hq₀ : 2^49 ≤ q := hR.trans hq.1.le
      have hqpos : 0 < q := by omega
      exact (shifted_ramanujan_model_arc_energy_le hq₀ (hq.2.trans hQ) hD
        (hDiv q hqpos.ne') s (A q) (hA q) w hw hw₀ hw₁ hlow
        (hρ₀ q) (hρ₁ q)).trans (mul_le_mul_of_nonneg_left hCard (mul_nonneg hK (by positivity)))
    _ = (K*((n:ℝ)+1)) * ∑ q ∈ Ioc R Q, (q:ℝ)^p := by rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ _ := by
      calc
        _ ≤ (K*((n:ℝ)+1)) * (24000*(R:ℝ)^(-(1/24000):ℝ)) := by gcongr
        _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.squarefree_shifted_packet_grid_count_le
#print axioms Goldbach.PrivateResearch.shifted_packet_grid_count_le_of_odd_factor
#print axioms Goldbach.PrivateResearch.shifted_ramanujan_model_arc_energy_le
#print axioms Goldbach.PrivateResearch.shifted_ramanujan_model_tail_le
