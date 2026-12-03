import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace HarmonicIntervals

def mass (s : Finset ℕ+) : ℚ := ∑ n ∈ s, ((n.val : ℚ)⁻¹)

theorem equal_denominators {s t : Finset ℕ+} {k : ℕ}
    (hk : mass s + mass t = k) : (mass s).den = (mass t).den := by
  have h : mass s = (k : ℚ) - mass t := eq_sub_of_add_eq hk
  rw [h, Rat.natCast_sub_den]

theorem singleton_partner {s : Finset ℕ+} {m : ℕ+} {k : ℕ}
    (hk : mass s + mass {m} = k) : (mass s).den = m.val := by
  rw [equal_denominators hk]
  simp only [mass, Finset.sum_singleton]
  exact Rat.inv_natCast_den_of_pos m.property

private theorem prime_free_den {p : ℕ} (hp : p.Prime) (s : Finset ℕ+)
    (hs : ∀ n ∈ s, ¬p ∣ n.val) : ¬p ∣ (mass s).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [mass] using hp.not_dvd_one
  | insert a s ha ih =>
    have h₁ := hs a (Finset.mem_insert_self a s)
    have h₂ := ih (fun n hn => hs n (Finset.mem_insert_of_mem hn))
    rw [mass, Finset.sum_insert ha]
    change ¬p ∣ (((a.val : ℚ)⁻¹) + mass s).den
    intro hd
    have hm := hd.trans (Rat.add_den_dvd _ _)
    have hden : ((a.val : ℚ)⁻¹).den = a.val := Rat.inv_natCast_den_of_pos a.property
    exact (hp.dvd_mul.mp hm).elim (fun d => h₁ (d.trans (dvd_of_eq hden))) h₂

theorem unique_multiple_dvd_den {p : ℕ} {s : Finset ℕ+} {u : ℕ+}
    (hp : p.Prime) (hu : u ∈ s) (hpu : p ∣ u.val)
    (hrest : ∀ n ∈ s.erase u, ¬p ∣ n.val) : p ∣ (mass s).den := by
  have hsum : mass (s.erase u) + (u.val : ℚ)⁻¹ = mass s :=
    Finset.sum_erase_add _ _ hu
  have hterm : (u.val : ℚ)⁻¹ = mass s - mass (s.erase u) := by
    rw [← hsum]
    ring
  have hden : ((u.val : ℚ)⁻¹).den = u.val := Rat.inv_natCast_den_of_pos u.property
  have hdiv : p ∣ ((u.val : ℚ)⁻¹).den := hpu.trans (dvd_of_eq hden.symm)
  rw [hterm] at hdiv
  exact (hp.dvd_mul.mp (hdiv.trans (Rat.sub_den_dvd _ _))).resolve_right
    (prime_free_den hp _ hrest)

theorem singleton_prime_product {s : Finset ℕ+} {m : ℕ+} {k : ℕ} {primes : Finset ℕ}
    (hk : mass s + mass {m} = k)
    (hp : ∀ p ∈ primes, p.Prime)
    (hu : ∀ p ∈ primes, ∃ u ∈ s, p ∣ u.val ∧ ∀ n ∈ s.erase u, ¬p ∣ n.val) :
    ∏ p ∈ primes, p ∣ m.val := by
  apply Finset.prod_primes_dvd m.val (fun p h => (hp p h).prime)
  intro p h
  obtain ⟨u, hmem, hdvd, hrest⟩ := hu p h
  rw [← singleton_partner hk]
  exact unique_multiple_dvd_den (hp p h) hmem hdvd hrest

private theorem cofactor_residue {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hden : ¬p ∣ ((p : ℚ)⁻¹ + ((p : ℚ) * m)⁻¹).den) : p ∣ m + 1 := by
  let v : ℚ := (p : ℚ)⁻¹ + ((p : ℚ) * m)⁻¹
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hd' : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_ne_zero
  have hv : (v.num : ℚ) / v.den = (p : ℚ)⁻¹ + ((p : ℚ) * m)⁻¹ := v.num_div_den
  have hQ : (v.den : ℚ) * ((m : ℚ) + 1) = (p : ℚ) * (m * (v.num : ℚ)) := by
    calc
      _ = (p : ℚ) * (m * ((p : ℚ)⁻¹ + ((p : ℚ) * m)⁻¹)) * v.den := by
        field_simp [hp', hm']
      _ = _ := by rw [← hv]; field_simp [hd']
  have hZ : (v.den : ℤ) * ((m : ℤ) + 1) = (p : ℤ) * (m * (v.num : ℤ)) := by
    exact_mod_cast hQ
  have hz : (p : ℤ) ∣ (v.den : ℤ) * ((m : ℤ) + 1) := ⟨_, hZ⟩
  have hn : p ∣ v.den * (m + 1) := by exact_mod_cast hz
  exact (hp.dvd_mul.mp hn).resolve_left hden

theorem square_divides_partner_add_prime {s t : Finset ℕ+} {p y : ℕ+} {m k : ℕ}
    (hp : p.val.Prime) (hm : 0 < m) (hy : y.val = p.val * m)
    (hps : p ∈ s) (hyt : y ∈ t)
    (hs : ∀ n ∈ s.erase p, ¬p.val ∣ n.val)
    (ht : ∀ n ∈ t.erase y, ¬p.val ∣ n.val)
    (hk : mass s + mass t = k) : p.val ^ 2 ∣ y.val + p.val := by
  let rem := mass (s.erase p) + mass (t.erase y)
  have hrem : ¬p.val ∣ rem.den := by
    intro h
    exact (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd _ _))).elim
      (prime_free_den hp _ hs) (prime_free_den hp _ ht)
  have hs' : mass (s.erase p) + (p.val : ℚ)⁻¹ = mass s :=
    Finset.sum_erase_add _ _ hps
  have ht' : mass (t.erase y) + (y.val : ℚ)⁻¹ = mass t :=
    Finset.sum_erase_add _ _ hyt
  have hsplit : (p.val : ℚ)⁻¹ + (y.val : ℚ)⁻¹ = (k : ℚ) - rem := by
    rw [← hk, ← hs', ← ht']
    dsimp only [rem]
    ring
  have hden : ¬p.val ∣ ((p.val : ℚ)⁻¹ + ((p.val : ℚ) * m)⁻¹).den := by
    rw [hy, Nat.cast_mul] at hsplit
    rwa [hsplit, Rat.natCast_sub_den]
  obtain ⟨z, hz⟩ := cofactor_residue hp hm hden
  refine ⟨z, ?_⟩
  rw [hy]
  calc
    p.val * m + p.val = p.val * (m + 1) := by ring
    _ = p.val ^ 2 * z := by rw [hz]; ring

private theorem spaced_multiples (p : ℕ) {i j : ℕ} (h : i < j) :
    p * i + p ≤ p * j := by
  calc
    p * i + p = p * (i + 1) := by ring
    _ ≤ p * j := Nat.mul_le_mul_left p h

theorem singleton_window_product {a b m : ℕ+} {k : ℕ}
    (hk : mass (Finset.Icc a b) + mass {m} = k) :
    ∏ p ∈ (Finset.Icc a.val b.val).filter (fun p => p.Prime ∧ b.val < 2 * p),
      p ∣ m.val := by
  apply singleton_prime_product hk
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  · intro p hp
    obtain ⟨hbounds, hprime, htop⟩ := Finset.mem_filter.mp hp
    let q : ℕ+ := ⟨p, hprime.pos⟩
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hbounds
    have hq : q ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hlo, hhi⟩
    refine ⟨q, hq, dvd_refl p, ?_⟩
    intro n hn hdiv
    obtain ⟨hne, hin⟩ := Finset.mem_erase.mp hn
    obtain ⟨j, hj⟩ := hdiv
    have hpos : 0 < j := by
      by_contra h
      have hj0 : j = 0 := by omega
      rw [hj0, Nat.mul_zero] at hj
      exact n.property.ne' hj
    have hone : j ≠ 1 := by
      intro h
      rw [h, Nat.mul_one] at hj
      exact hne (Subtype.ext hj)
    have hh : 2 * p ≤ p * j := by
      calc
        2 * p = p * 2 := Nat.mul_comm _ _
        _ ≤ p * j := Nat.mul_le_mul_left p (by omega)
    have hb : n.val ≤ b.val := (Finset.mem_Icc.mp hin).2
    omega

theorem interval_partner {a b c d p y : ℕ+} {m k : ℕ}
    (hp : p.val.Prime) (hap : a ≤ p) (hpb : p ≤ b) (hb : b.val < 2 * p.val)
    (hcy : c ≤ y) (hyd : y ≤ d) (hd : d.val < c.val + p.val)
    (hm : 0 < m) (hy : y.val = p.val * m)
    (hk : mass (Finset.Icc a b) + mass (Finset.Icc c d) = k) :
    p.val ^ 2 ∣ y.val + p.val := by
  apply square_divides_partner_add_prime hp hm hy (Finset.mem_Icc.mpr ⟨hap, hpb⟩)
      (Finset.mem_Icc.mpr ⟨hcy, hyd⟩) _ _ hk
  · intro n hn
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hn
    have hle : n.val ≤ b.val := (Finset.mem_Icc.mp hmem).2
    rintro ⟨u, hu⟩
    have h0 : u ≠ 0 := by
      rintro rfl
      simp only [Nat.mul_zero] at hu
      exact n.property.ne' hu
    have h1 : u ≠ 1 := by
      rintro rfl
      have he : n.val = p.val := hu.trans (Nat.mul_one p.val)
      exact hne (Subtype.ext he)
    have hgap := spaced_multiples p.val (show 1 < u by omega)
    simp only [Nat.mul_one] at hgap
    omega
  · intro n hn
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hn
    obtain ⟨hcn, hnd⟩ := Finset.mem_Icc.mp hmem
    change c.val ≤ n.val at hcn
    change n.val ≤ d.val at hnd
    change c.val ≤ y.val at hcy
    change y.val ≤ d.val at hyd
    rintro ⟨u, hu⟩
    have hne' : u ≠ m := by
      rintro rfl
      exact hne (Subtype.ext (hu.trans hy.symm))
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hgap := spaced_multiples p.val hlt
      omega
    · have hgap := spaced_multiples p.val hgt
      omega

end HarmonicIntervals

#print axioms HarmonicIntervals.singleton_partner
#print axioms HarmonicIntervals.singleton_prime_product
#print axioms HarmonicIntervals.singleton_window_product
#print axioms HarmonicIntervals.interval_partner
