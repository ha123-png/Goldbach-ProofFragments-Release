import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators ComplexConjugate

namespace Goldbach.PrivateResearch

private theorem sum_edge_endpoint_le {E I : Type*} [DecidableEq I]
    (graph : Finset E) (vertices : Finset I) (degree : ℕ) (endpoint : E → I)
    (hVertices : ∀ e ∈ graph, endpoint e ∈ vertices)
    (hDegree : ∀ i ∈ vertices, (graph.filter fun e => endpoint e = i).card ≤ degree)
    (a : I → ℝ) (ha : ∀ i ∈ vertices, 0 ≤ a i) :
    (∑ e ∈ graph, a (endpoint e)) ≤ (degree : ℝ) * ∑ i ∈ vertices, a i := by
  calc
    _ = ∑ i ∈ vertices, ∑ _e ∈ graph.filter (fun e => endpoint e = i), a i :=
      (sum_fiberwise_of_maps_to' hVertices a).symm
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hDegree i hi)) (ha i hi)

/-- The sum of the absolute edge terms costs at most the common in-degree and out-degree
bound times the vertex square sum. -/
theorem sum_norm_factorGraph_le {I : Type*} [DecidableEq I]
    (vertices : Finset I) (graph : Finset (I × I)) (degree : ℕ)
    (hVertices : graph ⊆ vertices.product vertices)
    (hOut : ∀ i ∈ vertices, (graph.filter fun e => e.1 = i).card ≤ degree)
    (hIn : ∀ i ∈ vertices, (graph.filter fun e => e.2 = i).card ≤ degree)
    (f : I → ℂ) :
    (∑ e ∈ graph, ‖f e.1 * conj (f e.2)‖) ≤
      (degree : ℝ) * ∑ i ∈ vertices, ‖f i‖ ^ 2 := by
  have hLeft := sum_edge_endpoint_le graph vertices degree Prod.fst
    (fun e he => (mem_product.mp (hVertices he)).1) hOut
    (fun i => ‖f i‖ ^ 2) (fun i _ => sq_nonneg ‖f i‖)
  have hRight := sum_edge_endpoint_le graph vertices degree Prod.snd
    (fun e he => (mem_product.mp (hVertices he)).2) hIn
    (fun i => ‖f i‖ ^ 2) (fun i _ => sq_nonneg ‖f i‖)
  calc
    _ ≤ ∑ e ∈ graph, (‖f e.1‖ ^ 2 + ‖f e.2‖ ^ 2) / 2 := by
      apply sum_le_sum
      intro e _
      rw [Complex.norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖f e.1‖ - ‖f e.2‖)]
    _ = ((∑ e ∈ graph, ‖f e.1‖ ^ 2) + ∑ e ∈ graph, ‖f e.2‖ ^ 2) / 2 := by
      simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
    _ ≤ ((degree : ℝ) * (∑ i ∈ vertices, ‖f i‖ ^ 2) +
        (degree : ℝ) * (∑ i ∈ vertices, ‖f i‖ ^ 2)) / 2 :=
      div_le_div_of_nonneg_right (add_le_add hLeft hRight) (by norm_num)
    _ = _ := by ring

/-- The complex quadratic form of a directed finite graph is controlled by the diagonal. -/
theorem norm_factorGraph_le {I : Type*} [DecidableEq I]
    (vertices : Finset I) (graph : Finset (I × I)) (degree : ℕ)
    (hVertices : graph ⊆ vertices.product vertices)
    (hOut : ∀ i ∈ vertices, (graph.filter fun e => e.1 = i).card ≤ degree)
    (hIn : ∀ i ∈ vertices, (graph.filter fun e => e.2 = i).card ≤ degree)
    (f : I → ℂ) :
    ‖∑ e ∈ graph, f e.1 * conj (f e.2)‖ ≤ (degree : ℝ) * ∑ i ∈ vertices, ‖f i‖ ^ 2 :=
  (norm_sum_le _ _).trans (sum_norm_factorGraph_le vertices graph degree hVertices hOut hIn f)

/-- Signed real center weights and a multiplier bounded by one preserve the diagonal budget. -/
theorem abs_sum_weighted_factorGraph_le {I X : Type*} [DecidableEq I]
    (vertices : Finset I) (graph : Finset (I × I)) (degree : ℕ)
    (hVertices : graph ⊆ vertices.product vertices)
    (hOut : ∀ i ∈ vertices, (graph.filter fun e => e.1 = i).card ≤ degree)
    (hIn : ∀ i ∈ vertices, (graph.filter fun e => e.2 = i).card ≤ degree)
    (centers : Finset X) (w m : X → ℝ) (hm : ∀ x ∈ centers, |m x| ≤ 1)
    (f : X → I → ℂ) :
    |∑ x ∈ centers, w x * m x * (∑ e ∈ graph, f x e.1 * conj (f x e.2)).re| ≤
      (degree : ℝ) * ∑ x ∈ centers, |w x| * ∑ i ∈ vertices, ‖f x i‖ ^ 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [abs_mul, abs_mul]
  have hGraph := (Complex.abs_re_le_norm (∑ e ∈ graph, f x e.1 * conj (f x e.2))).trans
    (norm_factorGraph_le vertices graph degree hVertices hOut hIn (f x))
  have hMult := (mul_le_mul_of_nonneg_right (hm x hx)
    (abs_nonneg (∑ e ∈ graph, f x e.1 * conj (f x e.2)).re)).trans
    (by simpa only [one_mul] using hGraph)
  calc
    _ = |w x| * (|m x| * |(∑ e ∈ graph, f x e.1 * conj (f x e.2)).re|) := by
      rw [mul_assoc]
    _ ≤ |w x| * ((degree : ℝ) * ∑ i ∈ vertices, ‖f x i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hMult (abs_nonneg _)
    _ = _ := by ring

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.sum_norm_factorGraph_le
#print axioms Goldbach.PrivateResearch.norm_factorGraph_le
#print axioms Goldbach.PrivateResearch.abs_sum_weighted_factorGraph_le

