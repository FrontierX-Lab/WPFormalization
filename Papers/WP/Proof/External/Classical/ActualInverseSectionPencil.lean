import Papers.WP.Proof.External.Classical.ActualDualSectionPointTest

/-! The one-parameter family of sections evaluated at actual residue fields. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

open WP.Geometry.ModuleHomSheaf.LineFrame

variable {L : W.Modules}

open WP.Geometry

variable (q : W ⟶ Spec (CommRingCat.of K))

/-- The endomorphism of the structure module defined by a ground element. -/
def groundMultiplier (a : K) : unit W ⟶ unit W :=
  (actualGlobalUnitSectionEquiv (unit W)).symm (GroundSections.constants q a)

/-- Its action on every open is multiplication by the same ground element. -/
theorem groundMultiplier_apply (U : W.Opens) (a : K) (y : Γ(W, U)) :
    Scheme.Modules.Hom.app (groundMultiplier q a) U y = y * affineGroundConstants q U a := by
  let r := groundMultiplier q a
  have ht : affineGroundConstants q ⊤ = GroundSections.constants q :=
    congrArg (fun w => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ w) q.appLE_eq_app
  have hr := affineGroundConstants_restrict q (show U ≤ ⊤ from le_top)
  rw [ht] at hr
  have h : Scheme.Modules.Hom.app r ⊤ (1 : Γ(W, ⊤)) = GroundSections.constants q a :=
    (actualGlobalUnitSectionEquiv (unit W)).apply_symm_apply _
  let f := (homOfLE (show U ≤ ⊤ from le_top)).op
  have hh := PresheafOfModules.naturality_apply r.val f (1 : Γ(W, ⊤))
  change Scheme.Modules.Hom.app r U (W.presheaf.map f (1 : Γ(W, ⊤))) =
    W.presheaf.map f (Scheme.Modules.Hom.app r ⊤ (1 : Γ(W, ⊤))) at hh
  rw [map_one, h] at hh
  have h1 : Scheme.Modules.Hom.app r U (1 : Γ(W, U)) = affineGroundConstants q U a :=
    hh.trans (ConcreteCategory.congr_hom hr a)
  rw [← h1]
  have hy : (show Γ(unit W, U) from y) = y • (show Γ(unit W, U) from (1 : Γ(W, U))) :=
    (mul_one y).symm
  exact (congrArg (r.val.app (op U)).hom hy).trans ((r.val.app (op U)).hom.map_smul _ _)

variable (s t : L ⟶ unit W)

/-- The pencil is formed in the original Hom group, without a frame choice. -/
def sectionPencil (a : K) : L ⟶ unit W :=
  s + t ≫ groundMultiplier q a

/-- Evaluation is affine linear in the ground parameter, also at nonrational points. -/
theorem sectionPencil_value (a : K) (U : W.Opens) (x : W) (hx : x ∈ U) (z : Γ(L, U)) :
    W.evaluation U x hx (Scheme.Modules.Hom.app (sectionPencil q s t a) U z) =
      W.evaluation U x hx (Scheme.Modules.Hom.app s U z) +
        W.evaluation U x hx (Scheme.Modules.Hom.app t U z) *
          (affineGroundConstants q U ≫ W.evaluation U x hx) a := by
  change W.evaluation U x hx (Scheme.Modules.Hom.app s U z +
    Scheme.Modules.Hom.app (groundMultiplier q a) U (Scheme.Modules.Hom.app t U z)) = _
  rw [groundMultiplier_apply, map_add, map_mul]
  rfl

end WP.NefFoundations
