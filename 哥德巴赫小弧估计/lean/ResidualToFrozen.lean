import Conjectures.Cuts.Cutfcbd43eb77ae303b8b9062f2
import Conjectures.Cuts.Taske09c851025b79efb44eed763
import Conjectures.Cuts.Taskf16657ba8cc07cb0808b5c37
import Conjectures.Goldbach.PacketSpikesFromLateLevels

open Filter
open scoped Topology

namespace Goldbach.PrivateResearch

/-- The outstanding estimate on the exterior prime residual alone suffices
for the frozen deep-spike energy bound on multiples of six. -/
theorem frozenTargetOfPrimeResidual
    (hRem : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ,
      2601 * GoldbachResonantMajorArc.lateLength n + 20000 < 10000 * j →
      GoldbachResonantMajorArc.lateHeight n j < (n : ℝ) ^ (8 / 5 + δ) →
      GoldbachResonantMajorArc.lateHeight n j *
        (∫ t in (0 : ℝ)..1,
          (GoldbachResonantMajorArc.lateFarPrimeResidualBand n
            (GoldbachResonantMajorArc.lateHeight n j)).indicator (fun _ => (1 : ℝ)) t) ≤
        GoldbachResonantMajorArc.lateBudgetUnit n / 4) :
  (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ);
   have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I);
   have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5);
   have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);
   have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)};
   have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ);
   have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8;
   have x8 : ℕ → ℕ := fun (x8 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x8 / (2 : ℕ));
   have x9 : ℕ → ℝ → ℝ := fun (x9 : ℕ) (x10 : ℝ) => (∑ x11 ∈ Finset.range (x8 x9), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x11 + (1 : ℕ)) * x10)) / ↑(x8 x9);
   have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | x11 ∉ x5 x10 ∧ (1 / 2 : ℝ) < x9 x10 x11};
   have x11 : ℕ → (ℕ → Prop) → Set ℝ := fun (x11 : ℕ) (x12 : ℕ → Prop) => {x13 : ℝ | ∃ (x14 : ℕ) (x15 : ℕ), (1 : ℕ) ≤ x14 ∧ x14 ≤ x4 x11 ^ (2 : ℕ) ∧ x15 ≤ x14 ∧ x15.Coprime x14 ∧ x12 x14 ∧ |x13 - ↑x15 / ↑x14| ≤ ↑(x4 x11) ^ (2 : ℕ) / (↑x14 * ↑x11)};
   have x12 : ℕ → ℝ → ℝ := fun (x12 : ℕ) (x13 : ℝ) => ‖x3 x12 (x7 x12) x13‖ ^ (2 : ℕ);
   have x13 : ℕ → ℝ := fun (x13 : ℕ) => ↑x13 * ((1 : ℝ) + Real.log ↑x13) ^ (4 : ℕ);
   have x14 : Set ℝ → (ℝ → ℝ) → ℝ := fun (x14 : Set ℝ) (x15 : ℝ → ℝ) => intervalIntegral (x14.indicator x15) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; ∃ (x15 : ℕ), ∀ x16 ≥ x15, Even x16 → (∃ (x19 : ℕ), x16 = (6 : ℕ) * x19) → x14 ((x10 x16 \ x11 x16 fun (x20 : ℕ) => True) ∩ {x20 : ℝ | x13 x16 < x12 x16 x20}) (x12 x16) ≤ ↑x16 / (2304 : ℝ)) := by
  obtain ⟨δ, hδ, hResidual⟩ := hRem
  have hCounting := GoldbachResonantMajorArc.late_frozen_grid_from_primeResidual hδ hResidual
  have hLayers := Conjectures.Cuts.Cutfcbd43eb77ae303b8b9062f2
    Conjectures.Cuts.Taskf16657ba8cc07cb0808b5c37 hCounting
  obtain ⟨cutoff, hEnergy⟩ := Conjectures.Goldbach.PacketSpikesFromLateLevels hLayers
  exact ⟨cutoff, fun n hn he _ => hEnergy n hn he⟩

end Goldbach.PrivateResearch

#print axioms Goldbach.PrivateResearch.frozenTargetOfPrimeResidual
