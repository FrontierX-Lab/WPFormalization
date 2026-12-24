import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRationalCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableGenusZeroGeometricRigidity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableGenusZeroComponentBound
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalMiddleComponent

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

def Joined (A : Set (C)) : Prop :=
  ∀ P : (C) → Prop, (∃ Z ∈ A, P Z) → (∃ Z ∈ A, ¬ P Z) →
    ∃ Z ∈ A, ∃ W ∈ A, P Z ∧ ¬ P W ∧ ∃ x : X, x ∈ Z.val ∧ x ∈ W.val

def Shared (A : Set (C)) (Z : C) (x : X) : Prop :=
  x ∈ Z.val ∧ ∃ W ∈ A, W ≠ Z ∧ x ∈ W.val

def Region (A : Set (C)) : Set (Vertex X)
  | .inl Z => Z ∈ A
  | .inr x => ∃ Z ∈ A, Shared A Z x.val

def Tip (A : Set (C)) (Z : C) (x : X) : Prop :=
  Z ∈ A ∧ Shared A Z x ∧ ∀ y, Shared A Z y → y = x

variable {A : Set (IrreducibleComponent X)}

abbrev part (A : Set (C)) (Z : C) (h : Z ∈ A) : ↥(Region A) :=
  ⟨.inl Z,h⟩

theorem Shared.overlap {Z : C} {x : X} (h : Shared A Z x) :
    x ∈ irreducibleComponentOverlap X := by
  obtain ⟨hZ,W,_,hne,hW⟩ := h
  exact ⟨Z,W,hne.symm,hZ,hW⟩

abbrev node (A : Set (C)) (Z : C) (h : Z ∈ A) (x : X) (hx : Shared A Z x) :
    ↥(Region A) := ⟨.inr ⟨x,hx.overlap⟩,Z,h,hx⟩

abbrev subtree (A : Set (C)) := (graph X).induce (Region A)

/-- The induced incidence graph of a connected group of components is connected. -/
theorem Joined.connected (h : Joined A) (hne : A.Nonempty) : (subtree A).Connected := by
  obtain ⟨B,hB⟩ := hne
  let b := part A B hB
  let P (Z : C) := ∃ hZ, (subtree A).Reachable b (part A Z hZ)
  have ha (Z : C) (hZ : Z ∈ A) : (subtree A).Reachable b (part A Z hZ) := by
    by_contra hc
    obtain ⟨U,hu,V,hv,⟨_,hr⟩,hn,x,hx,hx'⟩ :=
      h P ⟨B,hB,hB,Reachable.refl b⟩ ⟨Z,hZ,fun ⟨_,h⟩ => hc h⟩
    have hne : V ≠ U := by
      intro e
      subst V
      exact hn ⟨hu,hr⟩
    let w := node A U hu x ⟨hx,V,hv,hne,hx'⟩
    have h₁ : (subtree A).Adj (part A U hu) w := hx
    have h₂ : (subtree A).Adj w (part A V hv) := hx'
    exact hn ⟨hv,hr.trans (h₁.reachable.trans h₂.reachable)⟩
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨b,?_⟩
  rintro ⟨Z|x,hx⟩
  · exact ha Z hx
  obtain ⟨Z,hZ,h⟩ := hx
  exact (ha Z hZ).trans (Adj.reachable (show (subtree A).Adj (part A Z hZ)
    ⟨.inr x,⟨Z,hZ,h⟩⟩ from h.1))

/-- A degree-one vertex is a geometric component with one attaching point.
An intersection vertex always has two distinct incident components. -/
theorem tip_of_unique {v : ↥(Region A)} (h : ∃! w, (subtree A).Adj v w) :
    ∃ (Z : C) (x : X), Tip A Z x ∧ v.val = .inl Z := by
  rcases v with ⟨Z|x,hv⟩
  · obtain ⟨⟨W|x,hw⟩,hW,hu⟩ := h
    · exact False.elim hW
    have hs : Shared A Z x.val := by
      obtain ⟨V,hV,ha,U,hU,hne,hb⟩ := hw
      by_cases h : V = Z
      · subst V
        exact ⟨ha,U,hU,hne,hb⟩
      exact ⟨hW,V,hV,h,ha⟩
    refine ⟨Z,x.val,⟨hv,hs,?_⟩,rfl⟩
    intro y hy
    have he := hu (node A Z hv y hy) hy.1
    exact congrArg Subtype.val (Sum.inr.inj (congrArg Subtype.val he))
  obtain ⟨U,hU,hu,V,hV,hne,hv⟩ := hv
  have he := h.unique (show (subtree A).Adj _ (part A V hV) from hv)
    (show (subtree A).Adj _ (part A U hU) from hu)
  exact (hne (Sum.inl.inj (congrArg Subtype.val he))).elim

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
