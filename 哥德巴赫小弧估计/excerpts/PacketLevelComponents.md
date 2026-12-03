# PacketLevelComponents 的独立证明片段

以下为原模块内按行号选出的证明片段。声明沿用原上下文中的记号与前置引理。整份混合来源模块的复编位置见[额外源码清单](../SUPPORT.tsv)。

原文件第 190–274 行。

```lean
private theorem superlevel_interval_decomposition (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ)
    (E : Finset ℝ) (hE : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = c → t ∈ E) :
    ∃ A : Finset ℝ, ∃ r : ℝ → ℝ, A.card ≤ E.card + 1 ∧
      (∀ a ∈ A, 0 ≤ a ∧ a < r a ∧ r a ≤ 1) ∧
      (∀ a ∈ A, ∀ b ∈ A, a < b → r a ≤ b) ∧
      {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ c < f t} = ⋃ a ∈ A, Set.Ioo a (r a) := by
  classical
  let C := E.filter (fun t => t ∈ Set.Ioo (0 : ℝ) 1 ∧ f t = c)
  let L := insert 0 C
  let R := insert 1 C
  let candidates (a : ℝ) := R.filter (fun b => a < b)
  have hc (t : ℝ) : t ∈ C ↔ t ∈ Set.Ioo (0 : ℝ) 1 ∧ f t = c := by
    change t ∈ E.filter _ ↔ _
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hE t h.1 h.2, h⟩⟩
  have hL (a : ℝ) (ha : a ∈ L) : 0 ≤ a ∧ a < 1 := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨le_rfl, zero_lt_one⟩
    · exact ⟨((hc a).mp ha).1.1.le, ((hc a).mp ha).1.2⟩
  have hR (b : ℝ) (hb : b ∈ R) : b ≤ 1 := by
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact le_rfl
    · exact ((hc b).mp hb).1.2.le
  have hne (a : ℝ) (ha : a ∈ L) : (candidates a).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., (hL a ha).2⟩⟩
  let r (a : ℝ) := if h : (candidates a).Nonempty then (candidates a).min' h else 1
  have hmem (a : ℝ) (ha : a ∈ L) : r a ∈ candidates a := by
    dsimp only [r]
    rw [dite_eq_left (hne a ha)]
    exact Finset.min'_mem _ _
  have hmin (a : ℝ) (ha : a ∈ L) (b : ℝ) (hb : b ∈ candidates a) : r a ≤ b := by
    dsimp only [r]
    rw [dite_eq_left (hne a ha)]
    exact Finset.min'_le _ _ hb
  have hgap (a : ℝ) (ha : a ∈ L) : 0 ≤ a ∧ a < r a ∧ r a ≤ 1 := by
    obtain ⟨hr, har⟩ := Finset.mem_filter.mp (hmem a ha)
    exact ⟨(hL a ha).1, har, hR _ hr⟩
  have hNoLevel (a : ℝ) (ha : a ∈ L) (t : ℝ) (ht : t ∈ Set.Ioo a (r a)) : f t ≠ c := by
    intro htc
    obtain ⟨ha₀, _, hr₁⟩ := hgap a ha
    have htC : t ∈ C := (hc t).mpr ⟨⟨ha₀.trans_lt ht.1, ht.2.trans_le hr₁⟩, htc⟩
    exact (not_le_of_gt ht.2) (hmin a ha t
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem htC, ht.1⟩))
  have hOrder (a : ℝ) (ha : a ∈ L) (b : ℝ) (hb : b ∈ L) (hab : a < b) : r a ≤ b := by
    have hb₀ := (hL a ha).1.trans_lt hab
    have hbC : b ∈ C := (Finset.mem_insert.mp hb).resolve_left (ne_of_gt hb₀)
    exact hmin a ha b (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hbC, hab⟩)
  let A := L.filter (fun a => ∃ t ∈ Set.Ioo a (r a), c < f t)
  refine ⟨A, r, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le ..).trans
      ((Finset.card_insert_le ..).trans (Nat.succ_le_succ (Finset.card_filter_le ..)))
  · intro a ha
    exact hgap a (Finset.mem_filter.mp ha).1
  · intro a ha b hb hab
    exact hOrder a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨ht, htf⟩
    let choices := L.filter (fun a => a < t)
    have hChoices : choices.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., ht.1⟩⟩
    let a := choices.max' hChoices
    have haChoice : a ∈ choices := Finset.max'_mem _ _
    obtain ⟨ha, hat⟩ := Finset.mem_filter.mp haChoice
    have htr : t < r a := by
      by_contra! hr
      have hr₁ : r a < 1 := hr.trans_lt ht.2
      have hraC : r a ∈ C := (Finset.mem_insert.mp (Finset.mem_filter.mp (hmem a ha)).1).resolve_left
        (ne_of_lt hr₁)
      have hEq : f (r a) = c := ((hc _).mp hraC).2
      have hrt : r a < t := hr.lt_of_ne (fun he => (ne_of_gt htf) (he ▸ hEq))
      have hrChoice : r a ∈ choices :=
        Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hraC, hrt⟩
      exact (not_le_of_gt (hgap a ha).2.1) (Finset.le_max' choices _ hrChoice)
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, t, ⟨hat, htr⟩, htf⟩, ⟨hat, htr⟩⟩
  · rintro ⟨a, ha, ht⟩
    obtain ⟨haL, x, hx, hxf⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha₀, _, hr₁⟩ := hgap a haL
    refine ⟨⟨ha₀.trans_lt ht.1, ht.2.trans_le hr₁⟩, ?_⟩
    by_contra! htf
    obtain ⟨u, hu, huf⟩ := intermediate_value_uIcc hf.continuousOn (mem_uIcc_of_ge htf hxf.le)
    have hu' : u ∈ Set.Ioo a (r a) := by
      change u ∈ Set.Icc (min x t) (max x t) at hu
      exact ⟨(lt_min hx.1 ht.1).trans_le hu.1, hu.2.trans_lt (max_lt hx.2 ht.2)⟩
```

原文件第 278–333 行。

```lean
noncomputable def pureHalfPacketMask (k : ℕ) : Set ℝ :=
  {t | (1 / 2 : ℝ) < (∑ j ∈ Finset.range k,
    Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (k : ℝ)}

private theorem pureHalfPacketMask_eq {k : ℕ} (hk : 0 < k) :
    pureHalfPacketMask k = {t | (k : ℝ) / 2 < orb g0 k (2 * t)} := by
  ext t
  rw [pureHalfPacketMask, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    lt_div_iff₀ (Nat.cast_pos.mpr hk), orb_g0_eq]
  have hs : (∑ j ∈ Finset.range k, Real.cos (2 * Real.pi * (2 : ℝ) ^ j * (2 * t))) =
      ∑ j ∈ Finset.range k, Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t) := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [pow_succ]
    ring
  rw [hs, show (1 / 2 : ℝ) * k = k / 2 by ring]

/-- On the unit interval the pure half-packet is, up to endpoints, a
pairwise disjoint union of at most `1 + 2 * 2^(k+1)` half-open intervals. -/
theorem pureHalfPacketMask_exists_intervals {k : ℕ} (hk : 0 < k) :
    ∃ A : Finset ℝ, ∃ r : ℝ → ℝ, A.card ≤ 1 + 2 * 2 ^ (k + 1) ∧
      (∀ a ∈ A, 0 ≤ a ∧ a < r a ∧ r a ≤ 1) ∧
      (↑A : Set ℝ).PairwiseDisjoint (fun a => Set.Ioc a (r a)) ∧
      (Set.Ioc (0 : ℝ) 1 ∩ pureHalfPacketMask k) =ᵐ[volume] ⋃ a ∈ A, Set.Ioc a (r a) := by
  classical
  let f (t : ℝ) := orb g0 k (2 * t)
  have hf : Continuous f := (orb_cont (by unfold g0; fun_prop) k).comp (by fun_prop)
  let E : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ f t = (k : ℝ) / 2}
  have hE : E.Finite ∧ E.ncard ≤ 2 * 2 ^ (k + 1) := ncard_resonance_boundary_le hk
  obtain ⟨A, r, hCard, hRange, hOrder, hEq⟩ := superlevel_interval_decomposition f hf ((k : ℝ) / 2)
    hE.1.toFinset (fun t ht he => hE.1.mem_toFinset.mpr ⟨⟨ht.1.le, ht.2.le⟩, he⟩)
  refine ⟨A, r, ?_, hRange, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hE.1] at hCard
    omega
  · intro a ha b hb hab
    apply Set.disjoint_left.mpr
    intro t htA htB
    rcases lt_or_gt_of_ne hab with hab | hba
    · exact (not_lt_of_ge (htA.2.trans (hOrder a ha b hb hab))) htB.1
    · exact (not_lt_of_ge (htB.2.trans (hOrder b hb a ha hba))) htA.1
  have hAvoid : ∀ᵐ t ∂volume, t ∉ ((A.image r : Finset ℝ) : Set ℝ) :=
    (A.image r).finite_toSet.countable.ae_notMem volume
  filter_upwards [hAvoid, (Ioo_ae_eq_Ioc : Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Ioc 0 1)] with t ht hUnit
  change t ∈ Set.Ioo (0 : ℝ) 1 ↔ t ∈ Set.Ioc 0 1 at hUnit
  rw [Set.mem_inter_iff, ← hUnit, pureHalfPacketMask_eq hk]
  change t ∈ {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ (k : ℝ) / 2 < f t} ↔ _
  rw [hEq]
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨a, ha, hta⟩
    exact ⟨a, ha, ⟨hta.1, hta.2.le⟩⟩
  · rintro ⟨a, ha, hta⟩
    have htar : t ≠ r a := fun he => ht (Finset.mem_coe.mpr (he.symm ▸ Finset.mem_image_of_mem r ha))
    exact ⟨a, ha, ⟨hta.1, hta.2.lt_of_ne htar⟩⟩

```
