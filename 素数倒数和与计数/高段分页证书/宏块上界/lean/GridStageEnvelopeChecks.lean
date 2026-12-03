import GridStageEnvelope

namespace MertensStageEnvelope

open MertensGlobalLmo MertensGridEdges MertensPiPsi

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_0 : stageCheckRange stageSummaryCheck 0 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_1 : stageCheckRange stageSummaryCheck 64 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_2 : stageCheckRange stageSummaryCheck 128 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_3 : stageCheckRange stageSummaryCheck 192 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_4 : stageCheckRange stageSummaryCheck 256 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_5 : stageCheckRange stageSummaryCheck 320 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_6 : stageCheckRange stageSummaryCheck 384 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_7 : stageCheckRange stageSummaryCheck 448 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_8 : stageCheckRange stageSummaryCheck 512 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_9 : stageCheckRange stageSummaryCheck 576 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_10 : stageCheckRange stageSummaryCheck 640 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_11 : stageCheckRange stageSummaryCheck 704 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_12 : stageCheckRange stageSummaryCheck 768 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_13 : stageCheckRange stageSummaryCheck 832 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_14 : stageCheckRange stageSummaryCheck 896 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_15 : stageCheckRange stageSummaryCheck 960 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_16 : stageCheckRange stageSummaryCheck 1024 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_17 : stageCheckRange stageSummaryCheck 1088 64 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_summaries_page_18 : stageCheckRange stageSummaryCheck 1152 48 = true := by
  decide +kernel

private theorem stage_summaries_pages (page : ℕ) (hp : page < 19) :
    stageCheckRange stageSummaryCheck (64 * page) (min 64 (1200 - 64 * page)) = true := by
  interval_cases page
  · exact stage_summaries_page_0
  · exact stage_summaries_page_1
  · exact stage_summaries_page_2
  · exact stage_summaries_page_3
  · exact stage_summaries_page_4
  · exact stage_summaries_page_5
  · exact stage_summaries_page_6
  · exact stage_summaries_page_7
  · exact stage_summaries_page_8
  · exact stage_summaries_page_9
  · exact stage_summaries_page_10
  · exact stage_summaries_page_11
  · exact stage_summaries_page_12
  · exact stage_summaries_page_13
  · exact stage_summaries_page_14
  · exact stage_summaries_page_15
  · exact stage_summaries_page_16
  · exact stage_summaries_page_17
  · exact stage_summaries_page_18

theorem checked_stage_summaries (t : ℕ) (ht : t < stagePanelCount) : stageSummaryCheck t = true := by
  change t < 1200 at ht
  have hp : t / 64 < 19 := by omega
  have he : 64 * (t / 64) + Nat.mod t 64 = t := Nat.div_add_mod t 64
  have hi : Nat.mod t 64 < min 64 (1200 - 64 * (t / 64)) :=
    lt_min_iff.mpr ⟨Nat.mod_lt t (by decide), by omega⟩
  simpa only [he] using stage_check_range_sound hi (stage_summaries_pages (t / 64) hp)

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_0 : stageCheckRange stageBlockCheck 0 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_1 : stageCheckRange stageBlockCheck 256 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_2 : stageCheckRange stageBlockCheck 512 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_3 : stageCheckRange stageBlockCheck 768 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_4 : stageCheckRange stageBlockCheck 1024 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_5 : stageCheckRange stageBlockCheck 1280 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_6 : stageCheckRange stageBlockCheck 1536 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_7 : stageCheckRange stageBlockCheck 1792 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_8 : stageCheckRange stageBlockCheck 2048 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_9 : stageCheckRange stageBlockCheck 2304 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_10 : stageCheckRange stageBlockCheck 2560 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_11 : stageCheckRange stageBlockCheck 2816 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_12 : stageCheckRange stageBlockCheck 3072 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_13 : stageCheckRange stageBlockCheck 3328 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_14 : stageCheckRange stageBlockCheck 3584 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_15 : stageCheckRange stageBlockCheck 3840 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_16 : stageCheckRange stageBlockCheck 4096 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_17 : stageCheckRange stageBlockCheck 4352 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_18 : stageCheckRange stageBlockCheck 4608 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_19 : stageCheckRange stageBlockCheck 4864 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_20 : stageCheckRange stageBlockCheck 5120 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_21 : stageCheckRange stageBlockCheck 5376 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_22 : stageCheckRange stageBlockCheck 5632 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_23 : stageCheckRange stageBlockCheck 5888 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_24 : stageCheckRange stageBlockCheck 6144 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_25 : stageCheckRange stageBlockCheck 6400 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_26 : stageCheckRange stageBlockCheck 6656 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_27 : stageCheckRange stageBlockCheck 6912 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_28 : stageCheckRange stageBlockCheck 7168 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_29 : stageCheckRange stageBlockCheck 7424 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_30 : stageCheckRange stageBlockCheck 7680 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_31 : stageCheckRange stageBlockCheck 7936 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_32 : stageCheckRange stageBlockCheck 8192 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_33 : stageCheckRange stageBlockCheck 8448 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_34 : stageCheckRange stageBlockCheck 8704 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_35 : stageCheckRange stageBlockCheck 8960 256 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem stage_blocks_page_36 : stageCheckRange stageBlockCheck 9216 216 = true := by
  decide +kernel

private theorem stage_blocks_pages (page : ℕ) (hp : page < 37) :
    stageCheckRange stageBlockCheck (256 * page) (min 256 (9432 - 256 * page)) = true := by
  interval_cases page
  · exact stage_blocks_page_0
  · exact stage_blocks_page_1
  · exact stage_blocks_page_2
  · exact stage_blocks_page_3
  · exact stage_blocks_page_4
  · exact stage_blocks_page_5
  · exact stage_blocks_page_6
  · exact stage_blocks_page_7
  · exact stage_blocks_page_8
  · exact stage_blocks_page_9
  · exact stage_blocks_page_10
  · exact stage_blocks_page_11
  · exact stage_blocks_page_12
  · exact stage_blocks_page_13
  · exact stage_blocks_page_14
  · exact stage_blocks_page_15
  · exact stage_blocks_page_16
  · exact stage_blocks_page_17
  · exact stage_blocks_page_18
  · exact stage_blocks_page_19
  · exact stage_blocks_page_20
  · exact stage_blocks_page_21
  · exact stage_blocks_page_22
  · exact stage_blocks_page_23
  · exact stage_blocks_page_24
  · exact stage_blocks_page_25
  · exact stage_blocks_page_26
  · exact stage_blocks_page_27
  · exact stage_blocks_page_28
  · exact stage_blocks_page_29
  · exact stage_blocks_page_30
  · exact stage_blocks_page_31
  · exact stage_blocks_page_32
  · exact stage_blocks_page_33
  · exact stage_blocks_page_34
  · exact stage_blocks_page_35
  · exact stage_blocks_page_36

theorem checked_stage_blocks (t : ℕ) (ht : t < highMacros) : stageBlockCheck t = true := by
  change t < 9432 at ht
  have hp : t / 256 < 37 := by omega
  have he : 256 * (t / 256) + Nat.mod t 256 = t := Nat.div_add_mod t 256
  have hi : Nat.mod t 256 < min 256 (9432 - 256 * (t / 256)) :=
    lt_min_iff.mpr ⟨Nat.mod_lt t (by decide), by omega⟩
  simpa only [he] using stage_check_range_sound hi (stage_blocks_pages (t / 256) hp)

theorem certified_stage_spare (channel : Fin 26 → ℕ → ℤ)
    (hstages : StageChannelEstimates channel) (hresidual : StageResidualDecomposition channel)
    (t : ℕ) (ht : t < highMacros) (i : ℕ) (hi : i < macroWidth t) :
    (certifiedMacroLiUpper128 t).1 + ((i + 1 : ℕ) : ℤ) * (certifiedMacroLiUpper128 t).2 +
      certifiedStageSpare ≤ residual (macroIndex t + i) :=
  stage_spare_from_checks channel checked_stage_summaries checked_stage_blocks
    hstages hresidual t ht i hi

theorem high_from_certified_stage_envelopes (channel : Fin 26 → ℕ → ℤ)
    (hstages : StageChannelEstimates channel) (hresidual : StageResidualDecomposition channel)
    (n : ℕ) (hn : 100000692368 < n) (hn' : n ≤ 10 ^ 12) : HighMeshCount n :=
  high_from_stage_envelopes channel checked_stage_summaries checked_stage_blocks
    hstages hresidual n hn hn'

#print axioms checked_stage_summaries
#print axioms checked_stage_blocks
#print axioms certified_stage_spare
#print axioms high_from_certified_stage_envelopes

end MertensStageEnvelope
