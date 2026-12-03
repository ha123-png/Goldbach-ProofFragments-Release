import ImprovedPacketTail
import PacketLevelComponents
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter MeasureTheory

namespace Goldbach.PrivateResearch

/-- The half-height packet on the unit interval, using the half-open
convention for its two endpoints. -/
noncomputable def halfPacketWindow (k : ℕ) : Set ℝ :=
  Set.Ioc (0 : ℝ) 1 ∩ {t | (k : ℝ) / 2 < ImprovedPacketTail.packet k t}

theorem halfPacketWindow_eq_pureHalfPacketMask {k : ℕ} (hk : 0 < k) :
    halfPacketWindow k = Set.Ioc (0 : ℝ) 1 ∩ pureHalfPacketMask k := by
  ext t
  simp only [halfPacketWindow, pureHalfPacketMask, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hk)]
  rw [show (1 / 2 : ℝ) * k = k / 2 by ring]
  rfl

private theorem halfPacketSuperlevel_measurable (k : ℕ) :
    MeasurableSet {t | (k : ℝ) / 2 < ImprovedPacketTail.packet k t} :=
  (isOpen_lt continuous_const (by unfold ImprovedPacketTail.packet; fun_prop)).measurableSet

theorem halfPacketWindow_measurable (k : ℕ) : MeasurableSet (halfPacketWindow k) :=
  measurableSet_Ioc.inter (halfPacketSuperlevel_measurable k)

theorem halfPacketWindow_measure_le (k : ℕ) :
    volume.real (halfPacketWindow k) ≤ 2 * (3340081 / 4000000 : ℝ)^k := by
  let D : Set ℝ := {t | (k : ℝ) / 2 < ImprovedPacketTail.packet k t}
  have hD : MeasurableSet D := halfPacketSuperlevel_measurable k
  have hfun :
      (fun t : ℝ => if (k : ℝ) / 2 < ∑ j ∈ Finset.range k,
        Real.cos (2 * Real.pi * (2 : ℝ)^(j+1) * t) then (1 : ℝ) else 0) =
        D.indicator (fun _ => (1 : ℝ)) := by
    funext t
    by_cases ht : (k : ℝ) / 2 < ImprovedPacketTail.packet k t
    · have hmem : t ∈ D := ht
      rw [Set.indicator_of_mem hmem, ite_eq_left]
      exact ht
    · have hmem : t ∉ D := ht
      rw [Set.indicator_of_notMem hmem, ite_eq_right]
      exact ht
  have h := ImprovedPacketTail.half_tail k
  rw [hfun, intervalIntegral.integral_of_le zero_le_one, integral_indicator hD,
    Measure.restrict_restrict hD, Set.inter_comm D, setIntegral_const, smul_eq_mul,
    mul_one] at h
  exact h

theorem packet_length_bounds {n : ℕ} (hn : 4 ≤ n) :
    ((2 : ℝ) ^ ImprovedPacketTail.length n)^2 ≤ (n : ℝ) ∧
      (n : ℝ) ≤ 4 * (4 : ℝ) ^ ImprovedPacketTail.length n := by
  let k := ImprovedPacketTail.length n
  have hl : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) hn
  have hk : k = Nat.log 2 n / 2 := by
    unfold k ImprovedPacketTail.length
    exact max_eq_right (by omega)
  constructor
  · have hSmall : k * 2 ≤ Nat.log 2 n := by omega
    have hPow : 2^(k*2) ≤ n := Nat.pow_le_of_le_log (by omega : n ≠ 0) hSmall
    rw [← pow_mul]
    exact_mod_cast hPow
  · have hLarge : Nat.log 2 n < 2*k+2 := by omega
    have hPow : n ≤ 2^(2*k+2) :=
      (Nat.lt_pow_of_log_lt (by decide : 1 < (2 : ℕ)) hLarge).le
    calc
      _ ≤ (2 : ℝ)^(2*k+2) := by exact_mod_cast hPow
      _ = _ := by change (2 : ℝ)^(2*k+2) = 4 * (4 : ℝ)^k
                  norm_num [pow_add, pow_mul]
                  ring

theorem packet_rho_length_power_le {n : ℕ} (hn : 4 ≤ n) :
    (3340081 / 4000000 : ℝ)^ImprovedPacketTail.length n ≤
      2 * (n : ℝ)^(-(1/8) : ℝ) := by
  let k := ImprovedPacketTail.length n
  let rho : ℝ := 3340081 / 4000000
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRho : rho^8 * 4 ≤ 1 := by norm_num [rho]
  have hPow : (rho^k * (n : ℝ)^(1/8 : ℝ))^8 ≤ (2 : ℝ)^8 := calc
    _ = (rho^8)^k * n := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm k 8, pow_mul, ← Real.rpow_mul_natCast hx.le]
      norm_num
    _ ≤ (rho^8)^k * (4 * (4 : ℝ)^k) :=
      mul_le_mul_of_nonneg_left (packet_length_bounds hn).2 (by positivity)
    _ = 4 * (rho^8 * 4)^k := by rw [mul_pow]; ring
    _ ≤ 4 := by
      simpa only [one_pow, mul_one] using
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRho k)
          (show (0 : ℝ) ≤ 4 by norm_num))
    _ ≤ _ := by norm_num
  have hProd : rho^k * (n : ℝ)^(1/8 : ℝ) ≤ 2 :=
    le_of_pow_le_pow_left₀ (n := 8) (by decide) (by norm_num) hPow
  calc
    _ ≤ 2 / (n : ℝ)^(1/8 : ℝ) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mpr hProd
    _ = _ := by rw [Real.rpow_neg hx.le, div_eq_mul_inv]

private theorem halfPacket_measure_power {n : ℕ} (hn : 4 ≤ n) :
    volume.real (halfPacketWindow (ImprovedPacketTail.length n)) ≤
      4 * (n : ℝ)^(-(1/8) : ℝ) := by
  calc
    _ ≤ 2 * (3340081 / 4000000 : ℝ)^ImprovedPacketTail.length n :=
      halfPacketWindow_measure_le _
    _ ≤ 2 * (2 * (n : ℝ)^(-(1/8) : ℝ)) :=
      mul_le_mul_of_nonneg_left (packet_rho_length_power_le hn) (by norm_num)
    _ = _ := by ring

/-- The half-packet probability and the per-component sampling cost are
uniformly smaller than `n^(-1/50)` above the long cutoff. -/
theorem eventually_halfPacket_sampling_scale :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, ⌊(n : ℝ)^(21/40 : ℝ)⌋₊ < p →
      volume.real (halfPacketWindow (ImprovedPacketTail.length n)) +
        (2 * (2 : ℝ)^(ImprovedPacketTail.length n+1) + 4) / (p : ℝ) ≤
        (n : ℝ)^(-(1/50) : ℝ) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT := (tendsto_rpow_atTop (show (0 : ℝ) < 1/200 by norm_num)).comp hNat
  have hGrowth := hT.eventually_ge_atTop 12
  filter_upwards [eventually_ge_atTop (4 : ℕ), hGrowth] with n hn hGrow
  intro p hp
  let k := ImprovedPacketTail.length n
  have hx1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have hx : 0 < (n : ℝ) := zero_lt_one.trans_le hx1
  have hpCut : (n : ℝ)^(21/40 : ℝ) ≤ p := (Nat.lt_of_floor_lt hp).le
  have hkSqrt : (2 : ℝ)^k ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (packet_length_bounds hn).1
  have hSqrt1 : (1 : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hx1)
  have hCost : 2 * (2 : ℝ)^(k+1) + 4 ≤ 8 * Real.sqrt n := by
    rw [pow_succ]
    linarith only [hkSqrt, hSqrt1]
  have hPieces : (2 * (2 : ℝ)^(k+1) + 4) / (p : ℝ) ≤
      8 * (n : ℝ)^(-(1/40) : ℝ) := calc
    _ ≤ (2 * (2 : ℝ)^(k+1) + 4) / (n : ℝ)^(21/40 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx _) hpCut
    _ ≤ (8 * Real.sqrt n) / (n : ℝ)^(21/40 : ℝ) :=
      div_le_div_of_nonneg_right hCost (Real.rpow_nonneg hx.le _)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hx]
      norm_num
  have hVol : volume.real (halfPacketWindow k) ≤ 4 * (n : ℝ)^(-(1/40) : ℝ) :=
    (halfPacket_measure_power hn).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num))
  calc
    _ ≤ 4 * (n : ℝ)^(-(1/40) : ℝ) + 8 * (n : ℝ)^(-(1/40) : ℝ) :=
      add_le_add hVol hPieces
    _ = 12 * (n : ℝ)^(-(1/40) : ℝ) := by ring
    _ ≤ (n : ℝ)^(1/200 : ℝ) * (n : ℝ)^(-(1/40) : ℝ) :=
      mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx]; norm_num

/-- The same uniform bound in the normalized mask convention used by the
finite interval decomposition. -/
theorem eventually_pureHalfPacket_sampling_scale :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, ⌊(n : ℝ)^(21/40 : ℝ)⌋₊ < p →
      volume.real (Set.Ioc (0 : ℝ) 1 ∩ pureHalfPacketMask (ImprovedPacketTail.length n)) +
        (2 * (2 : ℝ)^(ImprovedPacketTail.length n+1) + 4) / (p : ℝ) ≤
        (n : ℝ)^(-(1/50) : ℝ) := by
  filter_upwards [eventually_halfPacket_sampling_scale] with n hn
  have hk : 0 < ImprovedPacketTail.length n := by
    unfold ImprovedPacketTail.length
    exact (zero_lt_one : 0 < (1 : ℕ)).trans_le (le_max_left _ _)
  rw [← halfPacketWindow_eq_pureHalfPacketMask hk]
  exact hn

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.eventually_pureHalfPacket_sampling_scale
