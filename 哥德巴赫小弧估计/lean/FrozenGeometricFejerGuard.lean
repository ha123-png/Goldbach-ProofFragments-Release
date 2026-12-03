import FrozenGeometricTest
import FejerPowerLeakage
import NearRootFejerSeparation

open Filter Finset OAI.Problem337

namespace Goldbach.PrivateResearch.FrozenFarey

/-- Circular separation from every lift of a reduced rational follows from
the center and the two denominator-one endpoints of the cap. -/
theorem exterior_all_lifts {n Q H s b : ℕ} {x δ : ℝ} (hn : 0<n)
    (hx : x ∈ Set.Icc 0 1) (hout : x ∉ GoldbachGRHArcs.cap n Q H)
    (hs : 1≤s) (hsQ : s≤Q) (hb : b≤s) (hc : b.Coprime s)
    (hδ : δ ≤ (H:ℝ)/((s:ℝ)*n)) (k : ℤ) :
    δ ≤ |x-((b:ℝ)/s+(k:ℝ))| := by
  have hs1 : (1:ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hs0 : (0:ℝ) < s := zero_lt_one.trans_le hs1
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hReject (r a : ℕ) (hr : 1≤r) (hrQ : r≤Q) (ha : a≤r) (hC : a.Coprime r) :
      (H:ℝ)/((r:ℝ)*n) < |x-(a:ℝ)/r| := lt_of_not_ge fun hh =>
    hout ⟨r,a,hr,hrQ,ha,hC,hh⟩
  have hBase : δ ≤ (H:ℝ)/n := hδ.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg H)
    hn0 (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs1 hn0.le))
  have hL := hReject 1 0 le_rfl (hs.trans hsQ) (by decide) (by decide)
  have hR := hReject 1 1 le_rfl (hs.trans hsQ) le_rfl (by decide)
  simp only [Nat.cast_zero,Nat.cast_one,zero_div,one_mul,sub_zero,abs_of_nonneg hx.1] at hL
  simp only [Nat.cast_one,div_one,one_mul,abs_of_nonpos (sub_nonpos.mpr hx.2),neg_sub] at hR
  have hy0 : 0 ≤ (b:ℝ)/s := by positivity
  have hy1 : (b:ℝ)/s ≤ 1 := (div_le_one hs0).mpr (Nat.cast_le.mpr hb)
  rcases lt_trichotomy k 0 with hk|hk|hk
  · have hkR : (k:ℝ) ≤ -1 := by exact_mod_cast (show k≤ -1 by omega)
    exact (by linarith only [hBase,hL,hy1,hkR] : δ ≤ x-((b:ℝ)/s+(k:ℝ))).trans (le_abs_self _)
  · simpa only [hk,Int.cast_zero,add_zero] using hδ.trans (hReject s b hs hsQ hb hc).le
  · have hkR : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1≤k by omega)
    exact le_trans (by linarith only [hBase,hR,hy0,hkR] : δ ≤ -(x-((b:ℝ)/s+(k:ℝ)))) (neg_le_abs _)

/-- Pulling a mesh center back to its witness loses at most one mesh step.
Both the rational and the mesh center may cross the period boundary. -/
theorem fejer_grid_distance_of_lifts {x t c y d : ℝ} {z : ℤ}
    (hX : ∀ k : ℤ, 4*d ≤ |x-(y+(k:ℝ))|)
    (hC : |x-(c+(z:ℝ))| ≤ d) (hT : RealPhase.integerDistance (t-y) ≤ d) :
    d ≤ RealPhase.integerDistance (t-c) := by
  let a := round (t-y)
  let b := round (t-c)
  change |t-y-(a:ℝ)| ≤ d at hT
  change d ≤ |t-c-(b:ℝ)|
  have h := hX (z-b+a)
  push_cast at h
  have he : x-(y+((z:ℝ)-b+a)) = (x-(c+(z:ℝ))) + (-(t-c-(b:ℝ))) + (t-y-(a:ℝ)) := by ring
  rw [he] at h
  have hTri := abs_add_le ((x-(c+(z:ℝ))) + (-(t-c-(b:ℝ)))) (t-y-(a:ℝ))
  have hPair := abs_add_le (x-(c+(z:ℝ))) (-(t-c-(b:ℝ)))
  rw [abs_neg] at hPair
  linarith only [h,hTri,hPair,hT,hC,abs_nonneg (t-c-(b:ℝ))]

/-- For any fixed rational denominator cutoff the widened exclusion gives
more room than four times n^(-23/50), uniformly over reduced centers. -/
theorem eventually_geometricGuard_four_radii (S : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ frozenTrimmedGeometricTest n, ∀ s b : ℕ,
      1≤s → s≤S → b≤s → b.Coprime s → ∀ k : ℤ,
      4*(n:ℝ)^(-(23/50):ℝ) ≤ |x-((b:ℝ)/s+(k:ℝ))| := by
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp hc).eventually_ge_atTop
    (4*(S:ℝ))
  have hFloor := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).comp hc).eventually_ge_atTop 2
  have hQ : ∀ᶠ n : ℕ in atTop, S ≤ cutoff n :=
    UnconditionalSmallDenominatorTail.frozenQ_tendsto_atTop.eventually_ge_atTop S
  filter_upwards [eventually_ge_atTop (1:ℕ),hQ,hGrow,hFloor] with n hn hQS hg hf
  intro x hx s b hs hsS hb hcop k
  let D := ⌊(n:ℝ)^(1/20:ℝ)⌋₊
  let R := n.sqrt+1
  let H := 3*D*R+3*cutoff n
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs0 : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have hDfloor : (n:ℝ)^(1/20:ℝ) < (D:ℝ)+1 := Nat.lt_floor_add_one _
  have hD : (n:ℝ)^(1/20:ℝ) ≤ 3*(D:ℝ) := by linarith only [hDfloor,hf]
  have hR : Real.sqrt (n:ℝ) ≤ (R:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast (Nat.lt_succ_sqrt' n).le⟩
  have hH : (n:ℝ)^(11/20:ℝ) ≤ (H:ℝ) := by
    calc
      _ = (n:ℝ)^(1/20:ℝ)*Real.sqrt n := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_add hn0]; norm_num
      _ ≤ (3*(D:ℝ))*(R:ℝ) := mul_le_mul hD hR (Real.sqrt_nonneg _) (by positivity)
      _ ≤ _ := by dsimp only [H]; push_cast; positivity
  apply exterior_all_lifts hn (frozenTrimmedGeometricTest_subset_Icc n hx)
    (frozenTrimmedGeometricTest_not_mem_wide_cap hx) hs (hsS.trans hQS) hb hcop _ k
  apply (le_div_iff₀ (mul_pos hs0 hn0)).mpr
  calc
    _ = (4*(s:ℝ))*(n:ℝ)^(27/50:ℝ) := by
      rw [show (27/50:ℝ) = -(23/50)+1 by norm_num,Real.rpow_add hn0,Real.rpow_one]; ring
    _ ≤ (n:ℝ)^(1/100:ℝ)*(n:ℝ)^(27/50:ℝ) := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsS) (by norm_num : (0:ℝ)≤4)).trans hg)
      (Real.rpow_nonneg hn0.le _)
    _ = (n:ℝ)^(11/20:ℝ) := by rw [← Real.rpow_add hn0]; norm_num
    _ ≤ _ := hH

/-- A narrow neighborhood of a fixed-denominator rational center receives only
power-kernel leakage. The estimate is uniform in the choice of occupied mesh cells. -/
theorem eventually_geometricFejer_rational_leakage (S : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ J : Finset ℕ, J ⊆ range (packetFejerMesh n) →
      (∀ j ∈ J, ∃ x ∈ frozenTrimmedGeometricTest n, ∃ z : ℤ,
        |x-((j:ℝ)/(packetFejerMesh n:ℝ)+(z:ℝ))| ≤ 1/(packetFejerMesh n:ℝ)) →
      ∀ s b : ℕ, 1≤s → s≤S → b≤s → b.Coprime s → ∀ t : ℝ,
        RealPhase.integerDistance (t-(b:ℝ)/s) ≤ (n:ℝ)^(-(23/50):ℝ) →
        shiftedFejerPowerSum (packetFejerMesh n) J 64 t ≤ (n:ℝ)^(-3:ℝ) := by
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hG := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<289/100)).comp hc).eventually_ge_atTop 2
  filter_upwards [eventually_geometricGuard_four_radii S,eventually_packetFejerMesh_scale,
    eventually_ge_atTop (1:ℕ),hG] with n hGuard hScale hn hGrow
  intro J hJ hBack s b hs hsS hb hcop t ht
  let M := packetFejerMesh n
  let d := (n:ℝ)^(-(23/50):ℝ)
  have hn0 : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hn1 : (1:ℝ)≤n := Nat.one_le_cast.mpr hn
  have hd : 0<d := Real.rpow_pos_of_pos hn0 _
  have hM := packetFejerMesh_pos n
  have hMR : (0:ℝ)<M := Nat.cast_pos.mpr hM
  have hMesh : (n:ℝ)^(51/100:ℝ) ≤ (M:ℝ) := (rpow_lt_packetFejerMesh n).le
  have hInv : 1/(M:ℝ) ≤ d := by
    rw [show d = ((n:ℝ)^(23/50:ℝ))⁻¹ by exact Real.rpow_neg hn0.le _]
    rw [← one_div]
    apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn0 _)
    exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (23/50:ℝ)≤51/100)).trans hMesh
  have hDist (j : ℕ) (hj : j ∈ J) : d ≤ RealPhase.integerDistance (t-(j:ℝ)/M) := by
    obtain ⟨x,hx,z,hz⟩ := hBack j hj
    exact fejer_grid_distance_of_lifts (hGuard x hx s b hs hsS hb hcop) (hz.trans hInv) ht
  have hMd : (n:ℝ)^(1/20:ℝ) ≤ 2*(M:ℝ)*d := by
    calc
      _ = (n:ℝ)^(51/100:ℝ)*d := by dsimp only [d]; rw [← Real.rpow_add hn0]; norm_num
      _ ≤ (M:ℝ)*d := mul_le_mul_of_nonneg_right hMesh hd.le
      _ ≤ _ := by nlinarith only [mul_pos hMR hd]
  have hBase : 1/(2*(M:ℝ)*d) ≤ (n:ℝ)^(-(1/20):ℝ) := by
    rw [Real.rpow_neg hn0.le,← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn0 _) hMd
  calc
    _ ≤ (M:ℝ)*(1/(2*(M:ℝ)*d))^128 := shiftedFejerPowerSum_le_of_integerDistance hM hJ 64 hd hDist
    _ ≤ (2*(n:ℝ)^(51/100:ℝ))*((n:ℝ)^(-(1/20):ℝ))^128 :=
      mul_le_mul hScale.2.2 (pow_le_pow_left₀ (by positivity) hBase _) (by positivity) (by positivity)
    _ = 2*(n:ℝ)^(-(589/100):ℝ) := by
      rw [← Real.rpow_mul_natCast hn0.le,mul_assoc,← Real.rpow_add hn0]; norm_num
    _ ≤ (n:ℝ)^(289/100:ℝ)*(n:ℝ)^(-(589/100):ℝ) :=
      mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hn0.le _)
    _ = _ := by rw [← Real.rpow_add hn0]; norm_num

end Goldbach.PrivateResearch.FrozenFarey

#print axioms Goldbach.PrivateResearch.FrozenFarey.fejer_grid_distance_of_lifts
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_geometricGuard_four_radii
#print axioms Goldbach.PrivateResearch.FrozenFarey.eventually_geometricFejer_rational_leakage
