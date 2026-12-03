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
