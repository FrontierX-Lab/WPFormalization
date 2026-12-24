import Papers.WP.Proof.Geometry.V5PointedMeasured
import Mathlib.Data.Quot

/-! Generic proofs for the original representative-infimum construction.
No quotient distance is introduced as a new definition. -/
noncomputable section
namespace WP.V5.MeasuredGeometry.RepresentativeInfimum

open Set

variable {A : Type*} (r : A → A → Prop) (d : A → A → ℝ)

theorem relation_equivalence
    (hrefl : ∀ a, r a a) (hnonneg : ∀ a b, 0 ≤ d a b)
    (hsym : ∀ a b, d a b = d b a)
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (hzero : ∀ a b, d a b = 0 ↔ r a b) : Equivalence r := by
  refine ⟨hrefl, ?_, ?_⟩
  · intro a b hab
    apply (hzero b a).mp
    rw [hsym b a, (hzero a b).mpr hab]
  · intro a b c hab hbc
    apply (hzero a c).mp
    apply le_antisymm
    · calc d a c ≤ d a b + d b c := htri a b c
           _ = 0 := by rw [(hzero a b).mpr hab, (hzero b c).mpr hbc]; norm_num
    · exact hnonneg a c

theorem quotient_eq_iff (hr : Equivalence r) (a b : A) :
    Quot.mk r a = Quot.mk r b ↔ r a b :=
  Quot.eq.trans hr.eqvGen_iff

theorem distance_invariant
    (hsym : ∀ a b, d a b = d b a)
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (hzero : ∀ a b, d a b = 0 ↔ r a b)
    (a a' b b' : A) (ha : r a a') (hb : r b b') : d a b = d a' b' := by
  have ha0 : d a a' = 0 := (hzero a a').mpr ha
  have hb0 : d b b' = 0 := (hzero b b').mpr hb
  have ha0' : d a' a = 0 := by rw [hsym a' a]; exact ha0
  have hb0' : d b' b = 0 := by rw [hsym b' b]; exact hb0
  apply le_antisymm
  · calc d a b ≤ d a a' + d a' b := htri a a' b
         _ ≤ d a a' + (d a' b' + d b' b) := add_le_add le_rfl (htri a' b' b)
         _ = d a' b' := by rw [ha0, hb0']; ring
  · calc d a' b' ≤ d a' a + d a b' := htri a' a b'
         _ ≤ d a' a + (d a b + d b b') := add_le_add le_rfl (htri a b b')
         _ = d a b := by rw [ha0', hb0]; ring

theorem representative_inf_eq (hr : Equivalence r)
    (hinv : ∀ a a' b b', r a a' → r b b' → d a b = d a' b') (a b : A) :
    sInf {δ : ℝ | ∃ a' b' : A,
      Quot.mk r a' = Quot.mk r a ∧ Quot.mk r b' = Quot.mk r b ∧ δ = d a' b'} = d a b := by
  have hset : {δ : ℝ | ∃ a' b' : A,
      Quot.mk r a' = Quot.mk r a ∧ Quot.mk r b' = Quot.mk r b ∧ δ = d a' b'} = {d a b} := by
    ext δ
    constructor
    · rintro ⟨a', b', ha, hb, hδ⟩
      have hra : r a' a := (quotient_eq_iff r hr a' a).mp ha
      have hrb : r b' b := (quotient_eq_iff r hr b' b).mp hb
      exact hδ.trans (hinv a' a b' b hra hrb)
    · intro hδ
      exact ⟨a, b, rfl, rfl, hδ⟩
  rw [hset, csInf_singleton]

theorem metric_laws
    (hrefl : ∀ a, r a a) (hnonneg : ∀ a b, 0 ≤ d a b)
    (hsym : ∀ a b, d a b = d b a)
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (hzero : ∀ a b, d a b = 0 ↔ r a b) :
    let D := fun x y : Quot r => sInf {δ : ℝ | ∃ a b : A,
      Quot.mk r a = x ∧ Quot.mk r b = y ∧ δ = d a b}
    (∀ x y, 0 ≤ D x y) ∧
    (∀ x y, D x y = D y x) ∧
    (∀ x y z, D x z ≤ D x y + D y z) ∧
    (∀ x y, D x y = 0 ↔ x = y) := by
  let hr := relation_equivalence r d hrefl hnonneg hsym htri hzero
  have hinv := distance_invariant r d hsym htri hzero
  have hrep := representative_inf_eq r d hr hinv
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    induction x using Quot.ind with | mk a =>
      induction y using Quot.ind with | mk b =>
        rw [hrep a b]
        exact hnonneg a b
  · intro x y
    induction x using Quot.ind with | mk a =>
      induction y using Quot.ind with | mk b =>
        rw [hrep a b, hrep b a]
        exact hsym a b
  · intro x y z
    induction x using Quot.ind with | mk a =>
      induction y using Quot.ind with | mk b =>
        induction z using Quot.ind with | mk c =>
          rw [hrep a c, hrep a b, hrep b c]
          exact htri a b c
  · intro x y
    induction x using Quot.ind with | mk a =>
      induction y using Quot.ind with | mk b =>
        rw [hrep a b]
        exact (hzero a b).trans (quotient_eq_iff r hr a b).symm

end WP.V5.MeasuredGeometry.RepresentativeInfimum
