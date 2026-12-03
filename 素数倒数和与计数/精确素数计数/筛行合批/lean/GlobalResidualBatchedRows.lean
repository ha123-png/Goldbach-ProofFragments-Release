import GlobalFastGeometry

namespace MertensGather

open MertensGridEdges MertensBucketBitmap MertensHighBitmap MertensLmoPage MertensPhysicalPages

structure BatchScatter where
  shift : ℕ
  stayMask : ℕ
  moveMask : ℕ

def batchScatterPlan (unit : ℕ) : List Switch → List BatchScatter
  | [] => []
  | op :: tail => forceNat (fun stay => forceNat (fun move =>
      ⟨op.shift, stay, move⟩ :: batchScatterPlan unit tail)
      ((((op.mask >>> op.shift) <<< op.shift)) * unit)) (op.mask * unit)

def batchRoute : List BatchScatter → ℕ → ℕ
  | [], word => word
  | op :: tail, word => forceNat (fun inner =>
      (inner ^^^ (inner &&& op.stayMask)) ||| ((inner <<< op.shift) &&& op.moveMask)) (batchRoute tail word)

structure BatchField where
  keepMask : ℕ
  readMask : ℕ
  source : ℕ
  target : ℕ

def batchFieldPlan (stride unit : ℕ) : List FieldOp → List BatchField
  | [] => []
  | op :: tail => forceNat (fun keep => forceNat (fun readMask =>
      ⟨keep, readMask, op.off, op.dest⟩ :: batchFieldPlan stride unit tail)
      ((op.mask &&& lowBits (stride - op.off)) * unit)) (op.mask * unit)

def batchFields : List BatchField → ℕ → ℕ
  | [], word => word
  | op :: tail, word => forceNat (batchFields tail)
      ((word &&& op.keepMask) + (((word >>> op.source) &&& op.readMask) <<< op.target))

def packBatchRows (stride offset mask : ℕ) : List ℕ → ℕ
  | [] => 0
  | row :: tail => forceNat (fun inner => ((row >>> offset) &&& mask) + (inner <<< stride))
      (packBatchRows stride offset mask tail)

def unpackBatchRows (stride mask : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, word => forceNat (fun low => forceNat (fun rest => low :: unpackBatchRows stride mask n rest)
      (word >>> stride)) (word &&& mask)

structure BatchRowPlan where
  stride : ℕ
  outputMask : ℕ
  active : ℕ
  route : List BatchScatter
  finish : List BatchField

def preparedBatch (stride size outputMask active : ℕ) (switches : List Switch) (finishes : List FieldOp) : BatchRowPlan :=
  forceNat (fun unit => forceNat (fun live => ⟨stride, outputMask, live, batchScatterPlan unit switches,
    batchFieldPlan stride unit finishes⟩) (active * unit)) (repeatWord stride size 1)

def collectBatch (plan : BatchRowPlan) (offset inputMask : ℕ) (rawRows : List ℕ) : List ℕ :=
  forceNat (fun packed => forceNat (fun routed => forceNat (fun counts =>
    unpackBatchRows plan.stride plan.outputMask rawRows.length counts)
    (batchFields plan.finish (routed &&& plan.active))) (batchRoute plan.route packed))
    (packBatchRows plan.stride offset inputMask rawRows)

def groupedBatchRows (batch offset inputMask : ℕ) (plan : BatchRowPlan) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | _, [] => []
  | fuel + 1, rows => collectBatch plan offset inputMask (rows.take batch) ++
      groupedBatchRows batch offset inputMask plan fuel (rows.drop batch)

structure PhysicalRowProbe where
  level : ℕ
  physicalCount : ℕ
  checkedLayout : Bool
  active : ℕ
  switches : List Switch
  finishes : ℕ → List FieldOp
  rows : List ℕ

def withPhysicalRowGeometry {α : Type} (block floors lastFloor slots : ℕ) (rows : List ℕ)
    (f : PhysicalRowProbe → α) : α :=
  forceNat (fun unit => forceNat (fun mask =>
    withAllReductions (fun reduce => withAllFinishes (fun finishes =>
      let origin := block == 0
      let half (word : ℕ) := ((word + unit) >>> 1) &&& mask
      let widths := half ((floors >>> 128) + (lastFloor <<< (128 * 1023))) - (half floors - origin.toNat)
      let level := channelDepth lastFloor
      forceNat (fun active => withSwitches (makePlan (10 + level) active) (fun switches =>
        f ⟨level, slots, monotoneGate (2 ^ (10 + level)) slots 0 active switches,
          active, switches, finishes, rows⟩)) (fieldLive unit reduce level widths))))
    (repeatWord 128 1024 (2 ^ 29 - 1))) (ones 128 1024)

def withPhysicalRowProbe {α : Type} (block width : ℕ) (f : PhysicalRowProbe → α) : α :=
  forceNat (fun floors => forceNat (fun lastFloor =>
    forceNat (fun start => forceNat (fun stop =>
      forceNat (fun seed => withStageLists (buildSieveStages width seed factors 1) (fun stages =>
        forcedRows (applyStages width start seed stages (lowBits width)) (fun rows =>
          withPhysicalRowGeometry block floors lastFloor (stop - start) rows f))) (primeSeed 10000))
      ((lastFloor + 1) / 2)) (firstSlot block floors))
    (reducedStaticWord (block + 1) % 2 ^ 128)) (reducedStaticWord block)

def fullBatchProbe (batch : ℕ) (p : PhysicalRowProbe) : List ℕ :=
  let liveWidth := 2 ^ (10 + p.level)
  let plan := preparedBatch (max liveWidth 4096) batch (lowBits 4096) p.active p.switches (p.finishes p.level)
  groupedBatchRows batch 0 (lowBits liveWidth) plan p.rows.length p.rows

def rowProbeReference (p : PhysicalRowProbe) : List ℕ :=
  optimizedRows p.finishes p.level 0 p.active p.switches p.rows

end MertensGather
