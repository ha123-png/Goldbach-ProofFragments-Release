import LmoPageAnchorNumericalImported
import LmoPageAnchorProof

namespace MertensLmoPage

theorem actualAnchor_exact : Nat.primeCounting 717162635263 = 27313039356 :=
  anchor_count_eq_of_numerical (fun _ hi => realCoreNumerical hi) (fun _ hi => realSimpleNumerical hi)

theorem actualAnchor_primeCounting_exact : Nat.primeCounting 717162635263 = 27313039356 :=
  actualAnchor_exact

theorem actualAnchor_primeCounting : 27312991000 ≤ Nat.primeCounting 717162635263 := by
  rw [actualAnchor_primeCounting_exact]
  decide

end MertensLmoPage

#print axioms MertensLmoPage.actualAnchor_exact
#print axioms MertensLmoPage.actualAnchor_primeCounting_exact
#print axioms MertensLmoPage.actualAnchor_primeCounting
