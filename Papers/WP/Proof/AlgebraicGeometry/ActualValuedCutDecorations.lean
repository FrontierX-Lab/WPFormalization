import Papers.WP.Proof.AlgebraicGeometry.ActualValuedLeafRemoval

/-! Separating a stable rational tree along its attaching points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting

variable {K : Type} [Field K] {X Y Z T U : Scheme.{0}} {m n l : ℕ}
local notation "k" => Spec (CommRingCat.of K)


open WP.Geometry.ComponentStability WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.NonzeroProjectiveLine RationalTree SimpleGraph TopologicalSpace
open Scheme.IdealSheafData

open scoped ENat
local notation "C" => IrreducibleComponent X

def special (A : Set (C)) (z : Fin n → X) (D : C) : Set X :=
  {x | x ∈ D.val ∧ (x ∈ Set.range z ∨ Shared A D x)}

/-- A stable set of labels and intersections on the original components
of a remaining subtree. -/
structure Decorated (A : Set (C)) (z : Fin n → X) : Prop where
  injective : Function.Injective z
  unique : ∀ i, ∃! D, D ∈ A ∧ z i ∈ D.val
  three : ∀ D ∈ A, 3 ≤ (special A z D).encard

variable {A : Set (IrreducibleComponent X)} {D : IrreducibleComponent X} {x : X} {z : Fin n → X}

theorem labels_bound (t : Fin m → X) {B : Set X}
    (hc : B ⊆ Set.range t) (hb : 3 ≤ B.encard) : 3 ≤ m := by
  have hr : (Set.range t).encard ≤ m := by
    have h := Set.encard_image_le t Set.univ
    simpa only [Set.image_univ, Set.encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin] using h
  exact ENat.natCast_le_natCast.mp (show (↑(3 : ℕ) : ℕ∞) ≤ ↑m from
    hb.trans ((Set.encard_mono hc).trans hr))

theorem Decorated.single (h : Decorated A z) (ha : A = {D}) : 3 ≤ n := by
  subst A
  refine labels_bound z ?_ (h.three D (Set.mem_singleton D))
  rintro y ⟨_,hy|⟨_,W,hw,hne,_⟩⟩
  · exact hy
  exact (hne hw).elim

theorem Decorated.not_mark (h : Decorated A z) (hd : Tip A D x) : x ∉ Set.range z := by
  rintro ⟨i,rfl⟩
  obtain ⟨W,hW,hne,hx⟩ := hd.2.1.2
  exact hne ((h.unique i).unique ⟨hW,hx⟩ ⟨hd.1,hd.2.1.1⟩)

theorem Tip.count (h : Tip A D x) (hz : Decorated A z)
    (t : Fin m → X) (ht : ∀ i, z i ∈ D.val → z i ∈ Set.range t) : 2 ≤ m := by
  suffices 3 ≤ m + 1 by omega
  refine labels_bound (Fin.snoc t x) ?_ (hz.three D h.1)
  rintro y ⟨hy,⟨i,rfl⟩|hs⟩
  · obtain ⟨j,hj⟩ := ht i hy
    exact ⟨j.castSucc,by rw [Fin.snoc_castSucc, hj]⟩
  exact ⟨Fin.last m,by rw [Fin.snoc_last, h.2.2 y hs]⟩

theorem Decorated.remaining (h : Decorated A z) (hd : Tip A D x) (h₂ : Binary X)
    (t : Fin l → X) (ht : Function.Injective t)
    (hr : ∀ y, y ∈ Set.range t ↔ y ∈ Set.range z ∧ y ∉ D.val) :
    Decorated (remove A D) (Fin.snoc t x) := by
  constructor
  · exact Fin.snoc_injective_iff.mpr ⟨ht,fun hx => h.not_mark hd ((hr _).mp hx).1⟩
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact hd.neighbour h₂
    | cast i =>
      rw [Fin.snoc_castSucc]
      obtain ⟨⟨j,hj⟩,hne⟩ := (hr _).mp (Set.mem_range_self i)
      rw [← hj] at hne ⊢
      obtain ⟨E,⟨hE,hy⟩,hu⟩ := h.unique j
      exact ⟨E,⟨⟨hE,fun e => hne (e ▸ hy)⟩,hy⟩,fun W hw => hu W ⟨hw.1.1,hw.2⟩⟩
  intro W hW
  apply (h.three W hW.1).trans
  apply Set.encard_mono
  rintro y ⟨hy,hs⟩
  refine ⟨hy,?_⟩
  by_cases he : y ∈ D.val
  · exact Or.inl ⟨Fin.last l,by rw [Fin.snoc_last, hd.unique_point hW he hy]⟩
  rcases hs with hm | ⟨_,U,hU,hne,hu⟩
  · obtain ⟨j,hj⟩ := (hr _).mpr ⟨hm,he⟩
    exact Or.inl ⟨j.castSucc,by rw [Fin.snoc_castSucc, hj]⟩
  exact Or.inr ⟨hy,U,⟨hU,fun e => he (e ▸ hu)⟩,hne,hu⟩

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
