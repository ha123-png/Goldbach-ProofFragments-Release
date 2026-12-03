import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace MertensLmo

open Finset

def Rough (p n : ℕ) : Prop := n = 1 ∨ p ≤ n.minFac

instance (p n : ℕ) : Decidable (Rough p n) := by unfold Rough; infer_instance

theorem rough_iff {p n : ℕ} : Rough p n ↔ ∀ q, q.Prime → q ∣ n → p ≤ q :=
  Nat.le_minFac

theorem rough_mono {p q n : ℕ} (hpq : p ≤ q) (h : Rough q n) : Rough p n :=
  Or.imp id (hpq.trans ·) h

theorem rough_mul {p m : ℕ} (hp : p.Prime) : Rough p (p * m) ↔ Rough p m := by
  rw [rough_iff, rough_iff]
  constructor
  · intro h q hq hd
    exact h q hq (dvd_mul_of_dvd_right hd p)
  · intro h q hq hd
    rcases hq.dvd_mul.mp hd with hqp | hqm
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
    · exact h q hq hqm

theorem rough_next {p n : ℕ} (hp : p.Prime) : Rough (p + 1) n ↔ Rough p n ∧ ¬p ∣ n := by
  constructor
  · intro h
    exact ⟨rough_mono (Nat.le_succ p) h, fun hdiv => by
      have hh := rough_iff.mp h p hp hdiv
      omega⟩
  · rintro ⟨h, hnd⟩
    apply rough_iff.mpr
    intro q hq hdiv
    have hq' := rough_iff.mp h q hq hdiv
    have hne : q ≠ p := fun he => hnd (he ▸ hdiv)
    omega

def roughs (p x : ℕ) : Finset ℕ := (Icc 1 x).filter (Rough p)

def phi (p x : ℕ) : ℤ := (roughs p x).card

theorem mem_roughs {p x n : ℕ} : n ∈ roughs p x ↔ (1 ≤ n ∧ n ≤ x) ∧ Rough p n := by
  rw [roughs, mem_filter, mem_Icc]

theorem roughs_next_subset (p x : ℕ) : roughs (p + 1) x ⊆ roughs p x := by
  intro n hn
  obtain ⟨hn', hr⟩ := mem_roughs.mp hn
  exact mem_roughs.mpr ⟨hn', rough_mono (Nat.le_succ p) hr⟩

theorem roughs_removed {p x : ℕ} (hp : p.Prime) :
    roughs p x \ roughs (p + 1) x = (roughs p (x / p)).image (p * ·) := by
  ext n
  rw [mem_sdiff, mem_image]
  constructor
  · rintro ⟨hn, hnext⟩
    obtain ⟨⟨hn₁, hnx⟩, hr⟩ := mem_roughs.mp hn
    have hdiv : p ∣ n := by
      by_contra! hh
      exact hnext (mem_roughs.mpr ⟨⟨hn₁, hnx⟩, (rough_next hp).mpr ⟨hr, hh⟩⟩)
    have hm : p * (n / p) = n := Nat.mul_div_cancel' hdiv
    have hpos : 1 ≤ n / p := Nat.pos_of_ne_zero fun hz =>
      (Nat.ne_of_gt hn₁) (by simpa only [hz, mul_zero] using hm.symm)
    refine ⟨n / p, mem_roughs.mpr ⟨⟨hpos, Nat.div_le_div_right hnx⟩, ?_⟩, hm⟩
    exact (rough_mul hp).mp (hm.symm ▸ hr)
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨⟨hm₁, hmx⟩, hmr⟩ := mem_roughs.mp hm
    have hri : (1 ≤ p * m ∧ p * m ≤ x) := by
      refine ⟨Nat.mul_pos hp.pos hm₁, ?_⟩
      exact Nat.mul_comm m p ▸ (Nat.le_div_iff_mul_le hp.pos).mp hmx
    exact ⟨mem_roughs.mpr ⟨hri, (rough_mul hp).mpr hmr⟩,
      fun h => ((rough_next hp).mp (mem_roughs.mp h).2).2 (dvd_mul_right p m)⟩

theorem phi_step {p x : ℕ} (hp : p.Prime) : phi (p + 1) x = phi p x - phi p (x / p) := by
  have hcard := Finset.card_sdiff_add_card_eq_card (roughs_next_subset p x)
  have hinj : Function.Injective (p * · : ℕ → ℕ) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [roughs_removed hp, Finset.card_image_of_injective _ hinj] at hcard
  unfold phi
  exact eq_sub_of_add_eq (by exact_mod_cast (Nat.add_comm _ _).trans hcard)

theorem roughs_skip {p x : ℕ} (hp : ¬p.Prime) : roughs (p + 1) x = roughs p x := by
  apply subset_antisymm (roughs_next_subset p x)
  intro n hn
  obtain ⟨hrange, hr⟩ := mem_roughs.mp hn
  refine mem_roughs.mpr ⟨hrange, ?_⟩
  rcases hr with h | h
  · exact Or.inl h
  · by_cases he : n = 1
    · exact Or.inl he
    · have hne : n.minFac ≠ p := fun he' => hp (he' ▸ Nat.minFac_prime he)
      exact Or.inr (by omega)

theorem phi_skip {p x : ℕ} (hp : ¬p.Prime) : phi (p + 1) x = phi p x := by
  rw [phi, roughs_skip hp]
  rfl

theorem roughs_below {p x : ℕ} (hx : 1 ≤ x) (hxp : x < p) : roughs p x = {1} := by
  ext n
  rw [mem_roughs, mem_singleton]
  constructor
  · rintro ⟨⟨hn₁, hnx⟩, h | h⟩
    · exact h
    · have hle := Nat.minFac_le hn₁
      omega
  · rintro rfl
    exact ⟨⟨le_rfl, hx⟩, Or.inl rfl⟩

theorem phi_below {p x : ℕ} (hx : 1 ≤ x) (hxp : x < p) : phi p x = 1 := by
  simp [phi, roughs_below hx hxp]

end MertensLmo
