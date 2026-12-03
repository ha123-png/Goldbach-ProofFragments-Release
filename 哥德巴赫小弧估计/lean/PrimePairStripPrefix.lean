import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

namespace Goldbach.PrivateResearch

private theorem abs_weighted_sum_le_of_prefix (w g : ℕ → ℝ) (n : ℕ) {E : ℝ}
    (hPrefix : ∀ m ≤ n, |∑ k ∈ range (m+1), w k| ≤ E) :
    |∑ k ∈ range (n+1), w k * g k| ≤
      E * (|g n| + ∑ k ∈ range n, |g (k+1)-g k|) := by
  let A (k : ℕ) := ∑ j ∈ range (k+1), w j
  let T (k : ℕ) := A k * (g (k+1)-g k)
  have hAbel : (∑ k ∈ range (n+1), w k * g k) =
      A n * g n - ∑ k ∈ range n, T k := by
    simpa only [smul_eq_mul, Nat.add_sub_cancel, A, T] using Finset.sum_range_by_parts' w g (n+1)
  rw [hAbel]
  calc
    _ ≤ |A n*g n| + |∑ k ∈ range n, T k| := abs_sub _ _
    _ ≤ |A n*g n| + ∑ k ∈ range n, |T k| :=
      add_le_add le_rfl (abs_sum_le_sum_abs T (range n))
    _ ≤ E*|g n| + ∑ k ∈ range n, E*|g (k+1)-g k| := by
      apply add_le_add
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hPrefix n le_rfl) (abs_nonneg _)
      · apply sum_le_sum
        intro k hk
        change |A k*(g (k+1)-g k)| ≤ _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hPrefix k (Nat.le_of_lt (mem_range.mp hk))) (abs_nonneg _)
    _ = _ := by rw [mul_add, mul_sum]

private def clippedPrefixLength (a b t : ℝ) : ℝ := min (max (t-a) 0) (b-a)

private theorem clippedPrefixLength_mono (a b : ℝ) : Monotone (clippedPrefixLength a b) :=
  fun _ _ h => min_le_min_right _ (max_le_max_right _ (sub_le_sub_right h _))

private theorem clippedPrefixLength_bounds {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    0 ≤ clippedPrefixLength a b t ∧ clippedPrefixLength a b t ≤ b-a :=
  ⟨le_min (le_max_right _ _) (sub_nonneg.mpr hab), min_le_right _ _⟩

/-- Continuous length of the allowed second-coordinate interval in a difference strip. -/
def differenceStripLength (a b lo hi x : ℝ) : ℝ :=
  clippedPrefixLength a b (x-lo)-clippedPrefixLength a b (x-hi)

/-- The cross section is the difference of two bounded monotone prefixes. The second
partial summation in the prime-pair strip therefore costs `3 * (b-a)`, independent of
the position of the strip and of the number of coefficients. -/
theorem abs_weighted_difference_strip_sum_le_of_prefix (w : ℕ → ℝ) (n : ℕ)
    {a b lo hi E : ℝ} (hab : a ≤ b) (hlo : lo ≤ hi)
    (hPrefix : ∀ m ≤ n, |∑ k ∈ range (m+1), w k| ≤ E) :
    |∑ k ∈ range (n+1), w k * differenceStripLength a b lo hi k| ≤ 3*E*(b-a) := by
  let f (c : ℝ) (k : ℕ) : ℝ := clippedPrefixLength a b ((k:ℝ)-c)
  let g (k : ℕ) : ℝ := differenceStripLength a b lo hi k
  have hf (c : ℝ) : Monotone (f c) := fun x y h =>
    clippedPrefixLength_mono a b (sub_le_sub_right (Nat.cast_le.mpr h) c)
  have hStep (c : ℝ) (k : ℕ) : 0 ≤ f c (k+1) - f c k := sub_nonneg.mpr (hf c (Nat.le_succ _))
  have hVar (c : ℝ) : (∑ k ∈ range n, (f c (k+1)-f c k)) ≤ b-a := by
    rw [sum_range_sub]
    have h1 : f c n ≤ b-a := (clippedPrefixLength_bounds hab ((n:ℝ)-c)).2
    have h0 : 0 ≤ f c 0 := (clippedPrefixLength_bounds hab (((0:ℕ):ℝ)-c)).1
    exact (sub_le_self _ h0).trans h1
  have hEnd : |g n| ≤ b-a := by
    have hOrder := clippedPrefixLength_mono a b (sub_le_sub_left hlo (n:ℝ))
    change |f lo n-f hi n| ≤ b-a
    rw [abs_of_nonneg (sub_nonneg.mpr hOrder)]
    exact (sub_le_self _ (clippedPrefixLength_bounds hab ((n:ℝ)-hi)).1).trans
      (clippedPrefixLength_bounds hab ((n:ℝ)-lo)).2
  have hSteps : (∑ k ∈ range n, |g (k+1)-g k|) ≤ (b-a)+(b-a) := by
    calc
      _ ≤ ∑ k ∈ range n, ((f lo (k+1)-f lo k)+(f hi (k+1)-f hi k)) := by
        apply sum_le_sum
        intro k _
        have hEq : g (k+1)-g k = (f lo (k+1)-f lo k)-(f hi (k+1)-f hi k) := by
          dsimp [g, f, differenceStripLength]
          ring
        rw [hEq]
        simpa only [abs_of_nonneg (hStep lo k), abs_of_nonneg (hStep hi k)] using
          abs_sub (f lo (k+1)-f lo k) (f hi (k+1)-f hi k)
      _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add (hVar lo) (hVar hi)
  calc
    _ ≤ E * (|g n| + ∑ k ∈ range n, |g (k+1)-g k|) := abs_weighted_sum_le_of_prefix w g n hPrefix
    _ ≤ E * ((b-a)+((b-a)+(b-a))) :=
      mul_le_mul_of_nonneg_left (add_le_add hEnd hSteps) ((abs_nonneg _).trans (hPrefix n le_rfl))
    _ = _ := by ring

private theorem abs_interval_prefix_error_of_rounding (p : ℕ → ℝ) {a b σ E : ℝ}
    {u v : ℕ} (hσ : 0 ≤ σ) (hRound : |(v:ℝ)-(u:ℝ)-(b-a)| ≤ 1)
    (hLeft : |p u - σ*u| ≤ E) (hRight : |p v - σ*v| ≤ E) :
    |p v - p u - σ*(b-a)| ≤ 2*E+σ := by
  have hSplit : p v-p u-σ*(b-a) = (p v-σ*v)-(p u-σ*u)+σ*((v:ℝ)-(u:ℝ)-(b-a)) := by ring
  rw [hSplit]
  calc
    _ ≤ |(p v-σ*v)-(p u-σ*u)|+|σ*((v:ℝ)-(u:ℝ)-(b-a))| := abs_add_le _ _
    _ ≤ (E+E)+σ*1 := add_le_add ((abs_sub _ _).trans (add_le_add hRight hLeft)) (by
      rw [abs_mul, abs_of_nonneg hσ]
      exact mul_le_mul_of_nonneg_left hRound hσ)
    _ = _ := by ring

/-- Passing from integer endpoints to `(a,b]` adds only one unit of model density. -/
theorem abs_floor_interval_prefix_error_le (p : ℕ → ℝ) {a b σ E : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hσ : 0 ≤ σ)
    (hLeft : |p ⌊a⌋₊ - σ*⌊a⌋₊| ≤ E) (hRight : |p ⌊b⌋₊ - σ*⌊b⌋₊| ≤ E) :
    |p ⌊b⌋₊ - p ⌊a⌋₊ - σ*(b-a)| ≤ 2*E+σ := by
  refine abs_interval_prefix_error_of_rounding p hσ ?_ hLeft hRight
  rw [abs_le]
  have ha₀ := Nat.floor_le ha
  have hb₀ := Nat.floor_le (ha.trans hab)
  have ha₁ := Nat.lt_floor_add_one a
  have hb₁ := Nat.lt_floor_add_one b
  constructor <;> linarith only [ha₀,hb₀,ha₁,hb₁]

/-- The same error bound for `[a,b)` uses the last integer strictly below each endpoint. -/
theorem abs_ceil_interval_prefix_error_le (p : ℕ → ℝ) {a b σ E : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hσ : 0 ≤ σ)
    (hLeft : |p (⌈a⌉₊-1) - σ*((⌈a⌉₊-1:ℕ):ℝ)| ≤ E)
    (hRight : |p (⌈b⌉₊-1) - σ*((⌈b⌉₊-1:ℕ):ℝ)| ≤ E) :
    |p (⌈b⌉₊-1) - p (⌈a⌉₊-1) - σ*(b-a)| ≤ 2*E+σ := by
  refine abs_interval_prefix_error_of_rounding p hσ ?_ hLeft hRight
  have hb : 1 ≤ b := ha.trans hab
  have hA : 1 ≤ ⌈a⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans_le ha)
  have hB : 1 ≤ ⌈b⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans_le hb)
  push_cast [Nat.cast_sub hA, Nat.cast_sub hB]
  rw [abs_le]
  have ha₀ := Nat.le_ceil a
  have hb₀ := Nat.le_ceil b
  have ha₁ := Nat.ceil_lt_add_one (zero_le_one.trans ha)
  have hb₁ := Nat.ceil_lt_add_one (zero_le_one.trans hb)
  constructor <;> linarith only [ha₀,hb₀,ha₁,hb₁]

/-- Clip an endpoint to the prime summation interval `[a,b]`. -/
def clippedStripEndpoint (a b t : ℝ) : ℝ := a + clippedPrefixLength a b t

/-- Transfer both reduced-class endpoint estimates to the weighted prime-pair strip.
The first endpoint error is multiplied by the second class density. The second
endpoint error is multiplied by the actual mass of the first class. These factors
allow a sum over paired unit classes without paying the number of classes twice. -/
theorem abs_pair_difference_strip_sum_le_of_prefix (f model : ℕ → ℝ) (p : ℕ → ℝ)
    (n : ℕ) {a b lo hi σ E₁ E₂ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ n)
    (hlo : lo ≤ hi) (hσ : 0 ≤ σ) (hf : ∀ k ∈ range (n+1), 0 ≤ f k)
    (hFirst : ∀ m ≤ n, |∑ k ∈ range (m+1), (f k-model k)| ≤ E₁)
    (hSecond : ∀ m ≤ n, |p m-σ*m| ≤ E₂) :
    |(∑ k ∈ range (n+1), f k *
        (p ⌊clippedStripEndpoint a b ((k:ℝ)-lo)⌋₊ -
          p ⌊clippedStripEndpoint a b ((k:ℝ)-hi)⌋₊)) -
      σ * (∑ k ∈ range (n+1), model k * differenceStripLength a b lo hi k)| ≤
      (2*E₂+σ) * (∑ k ∈ range (n+1), f k) + 3*σ*E₁*(b-a) := by
  let g (k : ℕ) := differenceStripLength a b lo hi k
  let l (k : ℕ) := clippedStripEndpoint a b ((k:ℝ)-hi)
  let r (k : ℕ) := clippedStripEndpoint a b ((k:ℝ)-lo)
  let G (k : ℕ) := p ⌊r k⌋₊ - p ⌊l k⌋₊
  have hEndpoint (k : ℕ) : |G k-σ*g k| ≤ 2*E₂+σ := by
    have hl0 : 0 ≤ l k := add_nonneg ha (clippedPrefixLength_bounds hab _).1
    have hlr : l k ≤ r k := by
      exact add_le_add le_rfl (clippedPrefixLength_mono a b (sub_le_sub_left hlo _))
    have hrn : r k ≤ (n:ℝ) := by
      have hb' := (clippedPrefixLength_bounds hab ((k:ℝ)-lo)).2
      change a + clippedPrefixLength a b ((k:ℝ)-lo) ≤ _
      linarith only [hb',hb]
    have hln := hlr.trans hrn
    have hLength : r k-l k = g k := by dsimp [r,l,g,clippedStripEndpoint,differenceStripLength]; ring
    have h := abs_floor_interval_prefix_error_le p hl0 hlr hσ
      (hSecond _ (Nat.floor_le_of_le hln)) (hSecond _ (Nat.floor_le_of_le hrn))
    exact hLength ▸ h
  have hWeighted : |∑ k ∈ range (n+1), f k*(G k-σ*g k)| ≤
      (2*E₂+σ) * (∑ k ∈ range (n+1), f k) := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    rw [abs_mul,abs_of_nonneg (hf k hk),mul_comm (f k)]
    exact mul_le_mul_of_nonneg_right (hEndpoint k) (hf k hk)
  have hStrip : |∑ k ∈ range (n+1), (f k-model k)*g k| ≤ 3*E₁*(b-a) :=
    abs_weighted_difference_strip_sum_le_of_prefix (fun k => f k-model k) n hab hlo hFirst
  change |(∑ k ∈ range (n+1), f k*G k) - σ*(∑ k ∈ range (n+1), model k*g k)| ≤ _
  have hEq : (∑ k ∈ range (n+1), f k*G k) - σ*(∑ k ∈ range (n+1), model k*g k) =
      (∑ k ∈ range (n+1), f k*(G k-σ*g k)) + σ*(∑ k ∈ range (n+1), (f k-model k)*g k) := by
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [hEq]
  calc
    _ ≤ |∑ k ∈ range (n+1), f k*(G k-σ*g k)| +
        |σ*(∑ k ∈ range (n+1), (f k-model k)*g k)| := abs_add_le _ _
    _ = |∑ k ∈ range (n+1), f k*(G k-σ*g k)| +
        σ*|∑ k ∈ range (n+1), (f k-model k)*g k| := by
      rw [abs_mul,abs_of_nonneg hσ]
    _ ≤ (2*E₂+σ)*(∑ k ∈ range (n+1), f k) + σ*(3*E₁*(b-a)) :=
      add_le_add hWeighted (mul_le_mul_of_nonneg_left hStrip hσ)
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.abs_weighted_difference_strip_sum_le_of_prefix
#print axioms Goldbach.PrivateResearch.abs_floor_interval_prefix_error_le
#print axioms Goldbach.PrivateResearch.abs_ceil_interval_prefix_error_le
#print axioms Goldbach.PrivateResearch.abs_pair_difference_strip_sum_le_of_prefix
