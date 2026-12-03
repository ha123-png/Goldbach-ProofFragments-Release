import ProductBlockCorrelationBudget
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FunProp

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Goldbach.PrivateResearch

noncomputable def energyOnPeriod (w : ℝ → ℝ) (f : ℝ → ℂ) : ℝ :=
  ∫ t in (0:ℝ)..1, w t * ‖f t‖^2

noncomputable def gramOnPeriod (w : ℝ → ℝ) (f g : ℝ → ℂ) : ℝ :=
  (∫ t in (0:ℝ)..1, (w t : ℂ) * f t * conj (g t)).re

private theorem energyOnPeriod_eq (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t) (f : ℝ → ℂ) :
    (∫ t in Set.Ioc (0:ℝ) 1, ‖(Real.sqrt (w t):ℂ)*f t‖^2) = energyOnPeriod w f := by
  unfold energyOnPeriod
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp only [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,Real.sq_sqrt (hw _)]

private theorem gramOnPeriod_eq (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t) (f g : ℝ → ℂ) :
    realBlockGram (volume.restrict (Set.Ioc (0:ℝ) 1))
      (fun t => (Real.sqrt (w t):ℂ)*f t) (fun t => (Real.sqrt (w t):ℂ)*g t) =
        gramOnPeriod w f g := by
  unfold realBlockGram gramOnPeriod
  rw [intervalIntegral.integral_of_le zero_le_one]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  simp only [map_mul,Complex.conj_ofReal]
  rw [mul_mul_mul_comm, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (hw t)]
  ring

private theorem signed_graph_le_on_period {ι : Type*} (I : Finset ι) (a : ι → ι → Prop) [DecidableRel a]
    (d : ℕ) (f : ι → ℝ → ℂ) (hf : ∀ i, Continuous (f i))
    (hO : ∀ i ∈ I, (I.filter (a i)).card ≤ d)
    (hI : ∀ i ∈ I, (I.filter (fun j => a j i)).card ≤ d) :
    (∑ i ∈ I, ∑ j ∈ I.filter (a i), realBlockGram (volume.restrict (Set.Ioc (0:ℝ) 1)) (f i) (f j)) ≤
      (d:ℝ) * (∑ i ∈ I, ∫ t in Set.Ioc (0:ℝ) 1, ‖f i t‖^2) := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  exact (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    le_abs_self (realBlockGram μ (f i) (f j))).trans
    (sum_abs_re_integral_mul_conj_le_of_degree μ I a d f hO hI (fun i _ =>
      (((hf i).norm.pow 2).intervalIntegrable (μ := volume) 0 1).1))

/-- A weighted two-coordinate decomposition with an explicit cost for the
two near graphs and their overlap, preserving the sign on the remaining edges. -/
theorem weighted_product_energy_le {P B : Type*} (S : Finset P) (T : Finset B)
    (nearP : P → P → Prop) (nearB : B → B → Prop) [DecidableRel nearP] [DecidableRel nearB]
    (dp db : ℕ) (F : P × B → ℝ → ℂ) (w : ℝ → ℝ) (hw : Continuous w) (hw₀ : ∀ t, 0 ≤ w t)
    (hF : ∀ i, Continuous (F i))
    (hpO : ∀ p ∈ S, (S.filter (nearP p)).card ≤ dp)
    (hpI : ∀ p ∈ S, (S.filter (fun r => nearP r p)).card ≤ dp)
    (hbO : ∀ b ∈ T, (T.filter (nearB b)).card ≤ db)
    (hbI : ∀ b ∈ T, (T.filter (fun c => nearB c b)).card ≤ db) :
    energyOnPeriod w (fun t => ∑ i ∈ S ×ˢ T, F i t) ≤
      (dp:ℝ)*(∑ p ∈ S, energyOnPeriod w (fun t => ∑ b ∈ T, F (p,b) t)) +
      (db:ℝ)*(∑ b ∈ T, energyOnPeriod w (fun t => ∑ p ∈ S, F (p,b) t)) +
      (dp:ℝ)*(db:ℝ)*(∑ i ∈ S ×ˢ T, energyOnPeriod w (F i)) +
      ∑ i ∈ S ×ˢ T, ∑ j ∈ (S ×ˢ T).filter (fun j => ¬nearP i.1 j.1 ∧ ¬nearB i.2 j.2),
        gramOnPeriod w (F i) (F j) := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  let G (i : P × B) (t : ℝ) := (Real.sqrt (w t):ℂ)*F i t
  have hc (i : P × B) : Continuous (G i) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hw)).mul (hF i)
  have hRow := signed_graph_le_on_period S nearP dp (fun p t => ∑ b ∈ T, G (p,b) t)
    (fun _ => continuous_finsetSum _ fun _ _ => hc _) hpO hpI
  have hCol := signed_graph_le_on_period T nearB db (fun b t => ∑ p ∈ S, G (p,b) t)
    (fun _ => continuous_finsetSum _ fun _ _ => hc _) hbO hbI
  have h := product_block_gram_le_of_near_budgets μ S T nearP nearB dp db G hpO hpI hbO hbI
    (fun i _ => (((hc i).norm.pow 2).intervalIntegrable (μ := volume) 0 1).1)
    (fun i _ j _ => (((hc i).mul (Complex.continuous_conj.comp (hc j))).intervalIntegrable (μ := volume) 0 1).1)
    hRow hCol (le_refl _)
  simpa only [G,μ,← Finset.mul_sum,energyOnPeriod_eq w hw₀,gramOnPeriod_eq w hw₀] using h

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.weighted_product_energy_le
