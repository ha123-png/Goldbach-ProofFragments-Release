# NearRootNonunitInputs 的独立证明片段

以下为原模块内按行号选出的证明片段。声明沿用原上下文中的记号与前置引理。整份混合来源模块的复编位置见[额外源码清单](../SUPPORT.tsv)。

原文件第 17–89 行。

```lean
/-- A shift by `j/g`, with `g ∣ q`, keeps the same error from the rational centre.
After reduction its denominator is at most `q`, so the error still satisfies the
inverse-square condition at that denominator. -/
theorem farey_shift_reduced {a q g : ℕ} (hq : 0 < q) (hg : 0 < g) (hDiv : g ∣ q)
    (j : ℕ) {t : ℝ} (hApprox : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    let b := a + j * (q / g)
    let d := b.gcd q
    let r := q / d
    let c := b / d
    0 < r ∧ r ≤ q ∧ IsCoprime (c : ℤ) (r : ℤ) ∧
      |t + (j : ℝ) / g - (c : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2 := by
  let b := a + j * (q / g)
  let d := b.gcd q
  let r := q / d
  let c := b / d
  change 0 < r ∧ r ≤ q ∧ IsCoprime (c : ℤ) (r : ℤ) ∧
    |t + (j : ℝ) / g - (c : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2
  have hd : 0 < d := Nat.gcd_pos_of_pos_right b hq
  have hdq : d ∣ q := Nat.gcd_dvd_right b q
  have hdb : d ∣ b := Nat.gcd_dvd_left b q
  have hrPos : 0 < r := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
  have hrLe : r ≤ q := Nat.div_le_self _ _
  have hCoprime : c.Coprime r := Nat.coprime_div_gcd_div_gcd hd
  have hqReal : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hgReal : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hdReal : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hProd : (g : ℝ) * ((q / g : ℕ) : ℝ) = (q : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hDiv
  have hShift : (j : ℝ) * ((q / g : ℕ) : ℝ) / q = (j : ℝ) / g := by
    apply (div_eq_iff hqReal).mpr
    rw [← hProd, ← mul_assoc, div_mul_cancel₀ _ hgReal]
  have hbReal : (b : ℝ) = (a : ℝ) + (j : ℝ) * ((q / g : ℕ) : ℝ) := by simp [b]
  have hBefore : (b : ℝ) / q = (a : ℝ) / q + (j : ℝ) / g := by
    rw [hbReal, add_div, hShift]
  have hbr : (c : ℝ) * (d : ℝ) = (b : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdb
  have hqr : (r : ℝ) * (d : ℝ) = (q : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdq
  have hAfter : (b : ℝ) / q = (c : ℝ) / r := by
    rw [← hbr, ← hqr, mul_div_mul_right _ _ hdReal]
  have hErr : t + (j : ℝ) / g - (c : ℝ) / r = t - (a : ℝ) / q := by
    rw [← hAfter, hBefore]
    ring
  refine ⟨hrPos, hrLe, hCoprime.isCoprime, ?_⟩
  rw [hErr]
  exact hApprox.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hrLe) 2))

/-- Transfer a bound on ordinary reduced rational approximants to the nonunit part
of any sharp polynomial. The local estimate can be supplied by either Vaughan
Type I theorem using the same phase convention. -/
theorem norm_noncoprime_polynomial_le_of_farey
    (I : Finset ℕ) (F : ℕ → ℂ) (t n R C : ℝ) {a q : ℕ}
    (hq : 0 < q) (ha : a.Coprime q) (hn : 0 ≤ n) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hApprox : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hLocal : ∀ (x : ℝ) (c : ℤ) (r : ℕ), 0 < r → r ≤ q → IsCoprime c (r : ℤ) →
      |x - (c : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2 →
      ‖residualPolynomial I F x‖ ≤ C * (n / (r : ℝ) + R + (r : ℝ))) :
    ‖residualPolynomial (I.filter fun k => ¬ k.Coprime q) F t‖ ≤
      C * (q.divisors.card : ℝ) *
        ((n / (q : ℝ)) * (q.divisors.card : ℝ) + R + (q : ℝ)) := by
  rw [noncoprime_polynomial_eq_shift_averages I F hq]
  apply norm_moebius_shift_averages_le (residualPolynomial I F) t n R C hq hn hR hC
  intro g hg
  have hDiv := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hg)
  have hPos := Nat.pos_of_dvd_of_pos hDiv hq
  refine norm_farey_shift_average_le (residualPolynomial I F) t n R C hq hPos hn hC
    (sum_gcd_shift_div_le ha hDiv) ?_
  intro j _
  let b := a + j * (q / g)
  let r := q / b.gcd q
  let c := b / b.gcd q
  obtain ⟨hr, hLe, hc, hErr⟩ := farey_shift_reduced hq hPos hDiv j hApprox
  exact hLocal _ (c : ℤ) r hr hLe hc (by simpa only [Int.cast_natCast] using hErr)

```

原文件第 145–155 行。

```lean
theorem norm_vonMangoldt_noncoprime_polynomial_le (I : Finset ℕ) {q X : ℕ} (hq : 0 < q)
    (hX : 0 < X) (hI : I ⊆ Finset.range (X + 1)) (t : ℝ) :
    ‖residualPolynomial (I.filter fun k => ¬ k.Coprime q) (fun k => (vonMangoldt k : ℂ)) t‖ ≤
      (q.primeFactors.card : ℝ) * Real.log (X : ℝ) := by
  rw [residualPolynomial_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ hI) (fun _ _ _ => vonMangoldt_nonneg)).trans
      (sum_vonMangoldt_noncoprime_le q X hq hX)
```
