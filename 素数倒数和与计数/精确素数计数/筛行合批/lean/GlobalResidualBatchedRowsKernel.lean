import GlobalResidualBatchedRows

namespace MertensGather

def physicalBatchAgreement (block width batch expected : ℕ) : Bool :=
  withPhysicalRowProbe block width (fun p =>
    p.checkedLayout && p.rows.length == 22 &&
      decide (0 < p.physicalCount ∧ p.physicalCount ≤ width) &&
      forcedRows (fullBatchProbe batch p) (fun actual =>
        (actual == rowProbeReference p) && (residueTuple actual == expected)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem physicalBatchAgreement_75000 :
    physicalBatchAgreement 75000 65536 22 388472354 = true := by decide +kernel

#print axioms physicalBatchAgreement_75000

end MertensGather

