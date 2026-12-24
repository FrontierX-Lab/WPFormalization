import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickMany

/-! Retraction to a three-pointed sphere with nonzero derivative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}



namespace Tail


open SepTree.Cutting
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
local notation "P" => Scheme.Modules.pullback


variable {S : Scheme.{0}}
    (C : StableMarkedCurveFamily k 0 3) (p : S ⟶ k)
    (B : StableMarkedCurveFamily S 0 3)

theorem to_three :
    ∃ (a : B.prestable.curve ⟶ C.prestable.curve)
      (h : B.prestable.marks 0 ≫ a = p ≫ C.prestable.marks 0),
      IsPullback a B.prestable.projection C.prestable.projection p ∧
      (∀ j, B.prestable.marks j ≫ a = p ≫ C.prestable.marks j) ∧
      IsIso (conormalMap (C.prestable.marks 0) (B.prestable.marks 0) a p h) := by
  let T := actualStableTrinion_isTerminal p
  let Z := cartesianStableFamily C p
  let b : B ⟶ Z := T.from B ≫ Groupoid.inv (T.from Z)
  let u := pullback.fst C.prestable.projection p
  let a := b.iso.hom ≫ u
  have hf (j) : Z.prestable.marks j ≫ u = p ≫ C.prestable.marks j :=
    cartesianMarks_fst _ _ _ C.prestable.section_eq _
  have hm (j) : B.prestable.marks j ≫ a = p ≫ C.prestable.marks j := by
    rw [show a = b.iso.hom ≫ u from rfl,← Category.assoc,b.marks]
    exact hf j
  have he : a ≫ C.prestable.projection = B.prestable.projection ≫ p := by
    unfold a u
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ p) b.hom_over
  refine ⟨a,hm 0,IsPullback.of_iso_pullback ⟨he⟩ b.iso rfl b.hom_over,hm,?_⟩
  have hh := (b.marks 0).trans (Category.id_comp _).symm
  have hi : IsIso (conormalMap (Z.prestable.marks 0) (B.prestable.marks 0)
      b.iso.hom (𝟙 _) hh) := by
    let r := (Scheme.Modules.pullbackId S).inv.app (conormal (Z.prestable.marks 0))
    have ht : IsIso (r ≫ conormalMap (Z.prestable.marks 0) (B.prestable.marks 0)
        b.iso.hom (𝟙 _) hh) :=
      inferInstanceAs (IsIso (stableMarkedCotangent_iso (Groupoid.inv b) 0).hom)
    exact IsIso.of_isIso_comp_left r _
  have hq : IsIso (conormalMap (C.prestable.marks 0) (Z.prestable.marks 0)
      u p (hf 0)) := stableMarkedCotangent_baseChangeMap_isIso C p 0
  unfold a
  rw [← conormal_post _ _ _ _ _ (hf 0) _ hh]
  infer_instance

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
