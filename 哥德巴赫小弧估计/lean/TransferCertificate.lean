import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Goldbach.PrivateResearch.TransferCertificate

noncomputable section

def parameter : ℝ := 13 / 20
def rate : ℝ := 1444617 / 1250000
def tailBase : ℝ := 3340081 / 4000000

private def d : ℝ := 13770184 / 100000000
private def c : ℝ := 160322 / 100000000
private def f : ℝ := 7245 / 1000000000

def doubledWeight (u : ℝ) : ℝ :=
  1 + d * (2 * u - 1) + c * (8 * u ^ 2 - 8 * u + 1) +
    f * (4 * (2 * u - 1) ^ 3 - 3 * (2 * u - 1))

def truncatedTransfer (u : ℝ) : ℝ :=
  (1 + c * (2 * u - 1)) *
      (1 + parameter ^ 2 / 2 * u + parameter ^ 4 / 24 * u ^ 2 +
        parameter ^ 6 / 720 * u ^ 3 + u ^ 4 / 1250000) +
    (d + f * (4 * u - 3)) *
      (parameter * u + parameter ^ 3 / 6 * u ^ 2 +
        parameter ^ 5 / 120 * u ^ 3 + u ^ 4 / 100000)

def bernsteinNumerator (u : ℝ) : ℝ :=
  329234770944 * (1 - u) ^ 5 + 2815736527872 * u * (1 - u) ^ 4 +
    1008143377248 * u ^ 2 * (1 - u) ^ 3 + 1071834303707 * u ^ 3 * (1 - u) ^ 2 +
    2885212069004 * u ^ 4 * (1 - u) + 328441576209 * u ^ 5

theorem transfer_remainder_eq (u : ℝ) :
    rate * doubledWeight u - truncatedTransfer u =
      bernsteinNumerator u / 2304000000000000000 := by
  unfold rate doubledWeight truncatedTransfer bernsteinNumerator parameter d c f
  ring

theorem bernsteinNumerator_pos {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < bernsteinNumerator u := by
  rcases lt_or_eq_of_le hu1 with h | rfl
  · have hpos : 0 < 1 - u := sub_pos.mpr h
    unfold bernsteinNumerator
    positivity
  · norm_num [bernsteinNumerator]

theorem truncatedTransfer_le_rate_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    truncatedTransfer u ≤ rate * doubledWeight u := by
  apply sub_nonneg.mp
  rw [transfer_remainder_eq]
  exact div_nonneg (bernsteinNumerator_pos hu0 hu1).le (by norm_num)

theorem rate_with_tilt : Real.exp (-parameter / 2) * rate ≤ tailBase := by
  have hsum : rate / tailBase ≤
      ∑ k ∈ Finset.range 9, (parameter / 2) ^ k / (k.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial, parameter, rate, tailBase]
  have hex : rate / tailBase ≤ Real.exp (parameter / 2) :=
    hsum.trans (Real.sum_le_exp_of_nonneg (by norm_num [parameter]) 9)
  rw [neg_div, Real.exp_neg, ← div_eq_inv_mul]
  exact (div_le_iff₀ (Real.exp_pos _)).2
    (by simpa only [mul_comm] using (div_le_iff₀ (by norm_num [tailBase])).mp hex)

end

end Goldbach.PrivateResearch.TransferCertificate
