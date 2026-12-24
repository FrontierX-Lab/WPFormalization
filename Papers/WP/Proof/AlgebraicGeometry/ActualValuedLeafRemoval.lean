import Papers.WP.Proof.AlgebraicGeometry.ActualValuedCutComponents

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

local notation "C" => IrreducibleComponent X

variable {A : Set (IrreducibleComponent X)} {D : IrreducibleComponent X} {x : X}

/-- A nontrivial subtree has two different leaves. -/
theorem two_tips [Finite (Vertex X)] (h : (graph X).IsTree) (hc : Joined A)
    (hn : A.Nontrivial) :
    ∃ (Z W : C) (x y : X), Tip A Z x ∧ Tip A W y ∧ W ≠ Z := by
  classical
  obtain ⟨D,hD,E,hE,hne⟩ := hn
  let : Nontrivial ↥(Region A) :=
    ⟨_, _, show part A D hD ≠ part A E hE from
      fun e => hne (Sum.inl.inj (congrArg Subtype.val e))⟩
  let : Fintype ↥(Region A) := Fintype.ofFinite _
  have ht : (subtree A).IsTree := ⟨hc.connected ⟨D,hD⟩,h.isAcyclic.induce _⟩
  obtain ⟨u,v,huv,hu,hv⟩ := ht.exists_ne_and_degree_eq_one
  obtain ⟨Z,x,hx,he⟩ := tip_of_unique (degree_eq_one_iff_existsUnique_adj.mp hu)
  obtain ⟨W,y,hy,hf⟩ := tip_of_unique (degree_eq_one_iff_existsUnique_adj.mp hv)
  refine ⟨Z,W,x,y,hx,hy,?_⟩
  intro e
  subst W
  exact huv (Subtype.ext (he.trans hf.symm))

def remove (A : Set (C)) (Z : C) : Set (C) := {W | W ∈ A ∧ W ≠ Z}

def Binary (X : Scheme.{0}) : Prop :=
  ∀ (x : X) (A B E : IrreducibleComponent X), x ∈ A.val → x ∈ B.val → x ∈ E.val →
    A = B ∨ A = E ∨ B = E

theorem Tip.neighbour (h : Tip A D x) (h₂ : Binary X) :
    ∃! E, E ∈ remove A D ∧ x ∈ E.val := by
  obtain ⟨E,hE,he,hx⟩ := h.2.1.2
  refine ⟨E,⟨⟨hE,he⟩,hx⟩,?_⟩
  rintro W ⟨⟨_,hw⟩,hy⟩
  exact ((h₂ x W E D hy hx h.2.1.1).resolve_right (not_or.mpr ⟨hw,he⟩))

theorem Tip.unique_point (h : Tip A D x) {W : C} (hW : W ∈ remove A D) {y : X}
    (hD : y ∈ D.val) (hy : y ∈ W.val) : y = x :=
  h.2.2 y ⟨hD,W,hW.1,hW.2,hy⟩

/-- Deleting a leaf keeps the remaining components connected. -/
theorem Joined.remove_tip (h : Joined A) (hd : Tip A D x) (h₂ : Binary X) :
    Joined (remove A D) := by
  classical
  obtain ⟨E,hE,hU⟩ := hd.neighbour h₂
  intro P hu hv
  let r (W : C) := if W = D then E else W
  have hr (W : C) (hW : W ∈ A) : r W ∈ remove A D := by
    by_cases hw : W = D
    · simpa only [r, ite_eq_left hw] using hE.1
    simpa only [r, ite_eq_right hw] using (show W ∈ remove A D from ⟨hW,hw⟩)
  obtain ⟨U,hU',hpu⟩ := hu
  obtain ⟨V,hV,hpv⟩ := hv
  have hru : r U = U := ite_eq_right hU'.2
  have hrv : r V = V := ite_eq_right hV.2
  obtain ⟨Z,hZ,W,hW,hz,hw,y,hy,hy'⟩ := h (fun B => P (r B))
    ⟨U,hU'.1,by simpa only [hru] using hpu⟩ ⟨V,hV.1,by simpa only [hrv] using hpv⟩
  refine ⟨_,hr Z hZ,_,hr W hW,hz,hw,?_⟩
  have he (F : C) (hF : F ∈ A) (hy : y ∈ F.val) (hd' : y ∈ D.val) : r F = E := by
    by_cases hf : F = D
    · exact ite_eq_left hf
    have hh : F ∈ remove A D := ⟨hF,hf⟩
    exact (ite_eq_right hf).trans (hU _ ⟨hh, (hd.unique_point hh hd' hy) ▸ hy⟩)
  by_cases hmem : y ∈ D.val
  · rw [he W hW hy' hmem] at hw
    rw [he Z hZ hy hmem] at hz
    exact (hw hz).elim
  have hz' : Z ≠ D := fun e => hmem (e ▸ hy)
  have hw' : W ≠ D := fun e => hmem (e ▸ hy')
  exact ⟨y,by simpa only [r, ite_eq_right hz'] using hy,
    by simpa only [r, ite_eq_right hw'] using hy'⟩

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
