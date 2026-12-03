import Conjectures.Cuts.Refute381823bab84c203ff962aeb2
import Conjectures.Cuts.Task6f12aa5e951b69594961b022
import Conjectures.Cuts.Task7297637066adea8289a754b2
import Conjectures.Goldbach.RhSchoenfeldPiAssembly
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi
import Main
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Sym.Card
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Q21ModFiveGate00
import Q21ModFiveGate01
import Q21ModFiveGate02
import Q21ModFiveGate03
import Q21ModFiveGate04
import Q21ModFiveGate05
import Q21ModFiveGate06
import Q21ModFiveGate07
import Q21ModFiveGate08
import Q21ModFiveGate09
import Q21ModFiveGate10
import Q21ModFiveGate11
import Q21ModFiveGate12
import Q21ModFiveGate13
import Q21ModFiveGate14
import Q21ModFiveGate15
import Q21ModFiveGate16
import Q21ModFiveGate17
import Q21ModFiveGate18
import Q21ModFiveGate19
import Q21ModFiveGate20
import Q21ModFiveGate21
import Q21ModFiveGate22
import Q21ModFiveGate23
import Q21ModFiveGate24
import Q21ModFiveGate25
import Q21ModFiveGate26
import Q21ModFiveGate27
import Q21ModFiveGate28
import Q21ModFiveGate29
import Q21ModFiveGate30
import Q21ModFiveGate31
import Q21ModFiveGate32
import Q21ModFiveGate33
import Q21ModFiveGate34
import Q21ModFiveGate35
import Q21ModFiveGate36

namespace MertensQ21StageGround
open MertensQ21StageFinish MertensPackedReciprocal MertensHalfMesh

noncomputable abbrev baselineWordProbe := MertensQ21StageBaselineGround.baseTop

theorem baselineExactProbe :
    baselineWordProbe = pack 64 wordCount (fun i => (baseAt (first+i)).toNat) :=
  MertensQ21StageBaselineGround.baseTop_sound

theorem localEqProbe (b : Nat) (hb : b<37) :
    MertensQ21ModFiveChunk.checkSlice b (MertensQ21StageBaselineGround.baselineSlice b) families =
      localCheck b baselineWordProbe values := by
  rw [values_eq]
  exact MertensQ21ModFiveChunk.checkSlice_eq rows_fit families_ok b baselineWordProbe _ hb
    (MertensQ21StageBaselineGround.baselineSlice_eq b hb)

end MertensQ21StageGround

namespace MertensQ21StageGround

open MertensQ21StageFinish

theorem checked : (b : Nat) → b < 37 → localCheck b baselineWord values = true
  | 0, _ => gate00
  | 1, _ => gate01
  | 2, _ => gate02
  | 3, _ => gate03
  | 4, _ => gate04
  | 5, _ => gate05
  | 6, _ => gate06
  | 7, _ => gate07
  | 8, _ => gate08
  | 9, _ => gate09
  | 10, _ => gate10
  | 11, _ => gate11
  | 12, _ => gate12
  | 13, _ => gate13
  | 14, _ => gate14
  | 15, _ => gate15
  | 16, _ => gate16
  | 17, _ => gate17
  | 18, _ => gate18
  | 19, _ => gate19
  | 20, _ => gate20
  | 21, _ => gate21
  | 22, _ => gate22
  | 23, _ => gate23
  | 24, _ => gate24
  | 25, _ => gate25
  | 26, _ => gate26
  | 27, _ => gate27
  | 28, _ => gate28
  | 29, _ => gate29
  | 30, _ => gate30
  | 31, _ => gate31
  | 32, _ => gate32
  | 33, _ => gate33
  | 34, _ => gate34
  | 35, _ => gate35
  | 36, _ => gate36
  | k+37, hk => by omega

end MertensQ21StageGround

namespace MertensHalfMesh

open MertensQ21StageGround
open MertensQ21StageFinish (localCheck)

noncomputable def wholeCheck : Bool :=
  (List.range 37).all (fun b => localCheck b baselineWord values)

theorem wholeCheck_ok : wholeCheck = true :=
  List.all_eq_true.mpr (fun b hb => checked b (List.mem_range.mp hb))

theorem count_of_check (hc : wholeCheck = true) (n : Nat)
    (hl : 100000692368 < n) (hu : n ≤ 10^12) : Count1914 n :=
  MertensQ21StageFinish.count_of_staged rows_fit values_eq baseline_exact
    (fun b hb => List.all_eq_true.mp hc b (List.mem_range.mpr hb)) n hl hu

end MertensHalfMesh

#print axioms MertensHalfMesh.wholeCheck_ok
#print axioms MertensHalfMesh.count_of_check

namespace MertensHighSquares

open Real Finset MertensPiPsi

abbrev RelaxedHighCountBound (k : ℝ) (n : ℕ) : Prop :=
  -(2964e-9 * n + k * √(n : ℝ) - 28) ≤ discrepancy standardOffset n * log n

end MertensHighSquares

namespace Q21ExportDecisionConsumerProbe

private theorem halfMeshComputed : MertensHalfMesh.wholeCheck = true :=
  MertensHalfMesh.wholeCheck_ok

theorem count_for_frozen_high (n : ℕ) (high : 100000692368 < n) (upper : n ≤ 10^12) :
    MertensHighSquares.RelaxedHighCountBound 1.914 n :=
  MertensHalfMesh.count_of_check halfMeshComputed n high upper

end Q21ExportDecisionConsumerProbe

#print axioms MertensQ21StageGround.baselineExactProbe
#print axioms MertensQ21StageGround.localEqProbe
#print axioms Q21ExportDecisionConsumerProbe.count_for_frozen_high
