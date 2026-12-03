import LmoRough
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace MertensLmo

open Finset

def primeBand (p x : ℕ) : Finset ℕ := (Nat.primesLE x).filter (p ≤ ·)

theorem mem_primeBand {p x n : ℕ} : n ∈ primeBand p x ↔ n ≤ x ∧ n.Prime ∧ p ≤ n := by
  rw [primeBand, mem_filter, Nat.mem_primesLE, and_assoc]

theorem primeBand_card {p x : ℕ} (hp : 0 < p) (hx : p - 1 ≤ x) :
    ((primeBand p x).card : ℤ) = (Nat.primeCounting x : ℤ) - Nat.primeCounting (p - 1) := by
  have hsub : (Nat.primesLE (p - 1)) ⊆ Nat.primesLE x := by
    intro n hn
    obtain ⟨hn', hprime⟩ := Nat.mem_primesLE.mp hn
    exact Nat.mem_primesLE.mpr ⟨hn'.trans hx, hprime⟩
  have he : primeBand p x = Nat.primesLE x \ Nat.primesLE (p - 1) := by
    ext n
    rw [mem_primeBand, mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    constructor
    · rintro ⟨hnx, hn, hp'⟩
      exact ⟨⟨hnx, hn⟩, fun hn' => by have := hn'.1; omega⟩
    · rintro ⟨⟨hnx, hn⟩, hnp⟩
      exact ⟨hnx, hn, by by_contra! hlt; exact hnp ⟨by omega, hn⟩⟩
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [← he, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc
  exact eq_sub_of_add_eq (by exact_mod_cast hc)

def semiprimePairs (p x : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (primeBand p x.sqrt).sigma (fun r => primeBand r (x / r))

def P2 (p x : ℕ) : ℤ := (semiprimePairs p x).card

theorem P2_sum (p x : ℕ) : P2 p x = ∑ r ∈ primeBand p x.sqrt,
    ((Nat.primeCounting (x / r) : ℤ) - Nat.primeCounting (r - 1)) := by
  rw [P2, semiprimePairs, Finset.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨hs, hprime, _⟩ := mem_primeBand.mp hr
  have hsq := Nat.le_sqrt.mp hs
  apply primeBand_card hprime.pos
  exact (Nat.sub_le r 1).trans ((Nat.le_div_iff_mul_le hprime.pos).mpr hsq)

theorem minFac_mul_primes {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hle : r ≤ s) :
    (r * s).minFac = r := by
  refine (Nat.minFac_le_of_dvd hr.two_le (dvd_mul_right r s)).antisymm ?_
  have h : Rough r (r * s) := (rough_mul hr).mpr (Or.inr (by simpa only [hs.minFac_eq] using hle))
  exact h.resolve_left (Nat.ne_of_gt (one_lt_mul'' hr.one_lt hs.one_lt))

def pairProduct (pair : (Σ _ : ℕ, ℕ)) : ℕ := pair.1 * pair.2

theorem pairProduct_injOn (p x : ℕ) :
    Set.InjOn pairProduct (semiprimePairs p x : Set (Σ _ : ℕ, ℕ)) := by
  rintro ⟨r, s⟩ h₁ ⟨r', s'⟩ h₂ he
  have h₁' := Finset.mem_sigma.mp h₁
  have h₂' := Finset.mem_sigma.mp h₂
  obtain ⟨_, hr, _⟩ := mem_primeBand.mp h₁'.1
  obtain ⟨_, hs, hrs⟩ := mem_primeBand.mp h₁'.2
  obtain ⟨_, hr', _⟩ := mem_primeBand.mp h₂'.1
  obtain ⟨_, hs', hrs'⟩ := mem_primeBand.mp h₂'.2
  change r * s = r' * s' at he
  have herr : r = r' := (minFac_mul_primes hr hs hrs).symm.trans
    ((congrArg Nat.minFac he).trans (minFac_mul_primes hr' hs' hrs'))
  subst r'
  have hes := Nat.eq_of_mul_eq_mul_left hr.pos he
  subst s'
  rfl

theorem composite_has_pair {p x n : ℕ} (hp : 2 ≤ p) (hcube : x < p ^ 3)
    (hn : n ∈ roughs p x) (hnot : ¬n.Prime) (hne : n ≠ 1) :
    n ∈ (semiprimePairs p x).image pairProduct := by
  obtain ⟨⟨hn₁, hnx⟩, hrough⟩ := mem_roughs.mp hn
  let r := n.minFac
  let s := n / r
  have hr : r.Prime := Nat.minFac_prime hne
  have hpr : p ≤ r := hrough.resolve_left hne
  have hmul : r * s = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hrs : r ≤ s := Nat.minFac_le_div hn₁ hnot
  have hsq : r ≤ x.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left r hrs).trans (hmul.le.trans hnx))
  have hs : s.Prime := by
    by_contra hns
    have hs1 : s ≠ 1 := by have := hr.two_le; omega
    have hsp : 0 < s := hr.pos.trans_le hrs
    have hsf : s.minFac.Prime := Nat.minFac_prime hs1
    have hdiv : s.minFac ∣ n := by
      rw [← hmul]
      exact dvd_mul_of_dvd_right (Nat.minFac_dvd s) r
    have hmin : p ≤ s.minFac := rough_iff.mp hrough _ hsf hdiv
    have hps : p ^ 2 ≤ s := (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self hsp hns)
    have htotal : p ^ 3 ≤ n := by
      rw [pow_succ, Nat.mul_comm (p ^ 2) p, ← hmul]
      exact Nat.mul_le_mul hpr hps
    omega
  have hd : s ≤ x / r := (Nat.le_div_iff_mul_le hr.pos).mpr (Nat.mul_comm r s ▸ hmul.le.trans hnx)
  exact Finset.mem_image.mpr ⟨⟨r, s⟩, Finset.mem_sigma.mpr
    ⟨mem_primeBand.mpr ⟨hsq, hr, hpr⟩, mem_primeBand.mpr ⟨hd, hs, hrs⟩⟩, hmul⟩

theorem pair_is_composite {p x n : ℕ} (hn : n ∈ (semiprimePairs p x).image pairProduct) :
    n ∈ roughs p x ∧ ¬n.Prime ∧ n ≠ 1 := by
  obtain ⟨⟨r, s⟩, hpair, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hr', hs'⟩ := Finset.mem_sigma.mp hpair
  obtain ⟨_, hr, hpr⟩ := mem_primeBand.mp hr'
  obtain ⟨hsx, hs, hrs⟩ := mem_primeBand.mp hs'
  have hmul : 1 < r * s := one_lt_mul'' hr.one_lt hs.one_lt
  refine ⟨mem_roughs.mpr ⟨⟨hmul.le, ?_⟩, Or.inr ?_⟩,
    Nat.not_prime_of_mul_eq rfl hr.ne_one hs.ne_one, hmul.ne'⟩
  · change r * s ≤ x
    exact Nat.mul_comm s r ▸ (Nat.le_div_iff_mul_le hr.pos).mp hsx
  · simpa only [pairProduct, minFac_mul_primes hr hs hrs] using hpr

theorem roughs_cube_split {p x : ℕ} (hp : 2 ≤ p) (hx : 1 ≤ x) (hcube : x < p ^ 3) :
    roughs p x = {1} ∪ (primeBand p x ∪ (semiprimePairs p x).image pairProduct) := by
  ext n
  simp only [mem_union, mem_singleton]
  constructor
  · intro hn
    by_cases he : n = 1
    · exact Or.inl he
    · by_cases hprime : n.Prime
      · have hn' := mem_roughs.mp hn
        exact Or.inr (Or.inl (mem_primeBand.mpr ⟨hn'.1.2, hprime,
          hprime.minFac_eq ▸ hn'.2.resolve_left he⟩))
      · exact Or.inr (Or.inr (composite_has_pair hp hcube hn hprime he))
  · rintro (rfl | hb | hpair)
    · exact mem_roughs.mpr ⟨⟨le_rfl, hx⟩, Or.inl rfl⟩
    · obtain ⟨hnx, hprime, hpn⟩ := mem_primeBand.mp hb
      exact mem_roughs.mpr ⟨⟨hprime.pos, hnx⟩, Or.inr (by simpa only [hprime.minFac_eq] using hpn)⟩
    · exact (pair_is_composite hpair).1

theorem primeCounting_cube {p x : ℕ} (hp : 2 ≤ p) (hx : p - 1 ≤ x) (hcube : x < p ^ 3) :
    (Nat.primeCounting x : ℤ) = Nat.primeCounting (p - 1) + phi p x - 1 - P2 p x := by
  have hd₁ : Disjoint (primeBand p x) ((semiprimePairs p x).image pairProduct) := by
    exact Finset.disjoint_left.mpr fun _ ha hb => (pair_is_composite hb).2.1 (mem_primeBand.mp ha).2.1
  have hd₂ : Disjoint ({1} : Finset ℕ) (primeBand p x ∪ (semiprimePairs p x).image pairProduct) := by
    apply Finset.disjoint_left.mpr
    intro n hn hb
    rw [mem_singleton] at hn
    rcases mem_union.mp hb with hprime | hcomp
    · exact (mem_primeBand.mp hprime).2.1.ne_one hn
    · exact (pair_is_composite hcomp).2.2 hn
  have hxi : 1 ≤ x := by omega
  have hcard : (roughs p x).card = 1 + ((primeBand p x).card + (semiprimePairs p x).card) := by
    rw [roughs_cube_split hp hxi hcube, Finset.card_union_of_disjoint hd₂,
      Finset.card_union_of_disjoint hd₁, Finset.card_singleton,
      Finset.card_image_of_injOn (pairProduct_injOn p x)]
  have hcard' : phi p x = 1 + (((primeBand p x).card : ℤ) + P2 p x) := by
    unfold phi P2
    exact_mod_cast hcard
  rw [primeBand_card (by omega) hx] at hcard'
  omega

end MertensLmo
