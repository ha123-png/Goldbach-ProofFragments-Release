import TeamFiniteFejerWindows

open Finset GoldbachCircleToolkit

private def signedSample (k : ℕ) : ℝ := if k = 0 then 1 else if k = 1 then -1 else 2

example : fejerWindowStarts 2 2 = {-1, 0, 1, 2} := by decide
example : fejerWindowIndices 2 2 (-1) = {0} := by decide
example : fejerWindowIndices 2 2 0 = {0, 1} := by decide
example : fejerWindowIndices 2 2 1 = {1, 2} := by decide
example : fejerWindowIndices 2 2 2 = {2} := by decide

example : fejerGram 2 2 (fun k l => signedSample k * signedSample l) = 3 := by
  norm_num [fejerGram, fejerWeight, signedSample, Finset.sum_range_succ]

example : fejerGram 2 1 (fun k l => signedSample k * signedSample l) = 6 := by
  norm_num [fejerGram, fejerWeight, signedSample, Finset.sum_range_succ]

example : fejerGram 0 4 (fun _ _ => (9 : ℝ)) = 9 := by
  norm_num [fejerGram, fejerWeight]
