import Papers.WP.Proof.External.Classical.ActualIntegralInverseSectionMono
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedIdealAffineSections

/-! A monic section with the prescribed image identifies the ambient ideal sheaf. -/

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

variable {Z : Scheme.{0}} (v : Z ⟶ W) [IsClosedImmersion v]
    (s : L ⟶ unit W) (h : ∀ U : W.affineOpens, v.ker.ideal U = sectionImage s U.val)

local notation "ρ" => WP.Geometry.SectionConormal.evaluation v

include h in
/-- The section annihilates the quotient on each affine open, hence on all opens. -/
theorem sectionImage_evaluation : s ≫ ρ = 0 := by
  apply schemeHom_ext_apply
  intro V x
  let D := (SheafOfModules.toSheaf W.ringCatSheaf).obj (cutModule v)
  apply TopCat.Presheaf.IsSheaf.section_ext D.property (U := op V)
  intro y hy
  obtain ⟨U, hu, hyu, hU⟩ := exists_isAffineOpen_mem_and_subset hy
  let f := (homOfLE (show U ≤ V from hU)).op
  refine ⟨U, hU, hyu, ?_⟩
  refine (PresheafOfModules.naturality_apply (s ≫ ρ).val f x).symm.trans ?_
  refine Eq.trans ?_ (PresheafOfModules.naturality_apply (0 : L ⟶ cutModule v).val f x)
  have p := h ⟨U, hu⟩
  rw [Scheme.Hom.ker_apply] at p
  have hm : (s.val.app (op U)).hom (L.val.map f x) ∈
      RingHom.ker (v.app U).hom := by
    rw [p]
    exact ⟨L.val.map f x, rfl⟩
  exact hm

include h in
private theorem image_bijective [Mono s] (a : L ⟶ ideal v) (ha : a ≫ inclusion v = s)
    (U : W.affineOpens) : Function.Bijective (Scheme.Modules.Hom.app a U.val) := by
  have hh (x : Γ(L, U.val)) : Scheme.Modules.Hom.app s U.val x =
      Scheme.Modules.Hom.app (inclusion v) U.val (Scheme.Modules.Hom.app a U.val x) := by
    rw [← ha, schemeHom_comp_apply]
  constructor
  · intro x y hxy
    have hi : Function.Injective (Scheme.Modules.Hom.app s U.val) :=
      app_injective ((SheafOfModules.toSheaf W.ringCatSheaf).map s) U.val
    apply hi
    rw [hh, hh, hxy]
  intro y
  have hy := (actualClosedIdealAffineSectionsEquiv v U y).property
  rw [actualClosedIdealAffineSectionsEquiv_coe, h U] at hy
  obtain ⟨x, hx⟩ := hy
  have hi : Function.Injective (Scheme.Modules.Hom.app (inclusion v) U.val) :=
    app_injective ((SheafOfModules.toSheaf W.ringCatSheaf).map (inclusion v)) U.val
  exact ⟨x, hi ((hh x).symm.trans hx)⟩

/-- The chosen inclusion is the original section under this isomorphism. -/
def sectionImageIdealIso [Mono s] : L ≅ ideal v := by
  let a : L ⟶ ideal v := kernel.lift ρ s (sectionImage_evaluation v s h)
  have ha : a ≫ inclusion v = s := kernel.lift_ι _ _ _
  have hb : Opens.IsBasis (Set.range (fun U : W.affineOpens => U.val)) := by
    rw [Subtype.range_val]
    exact W.isBasis_affineOpens
  have hc : IsIso ((SheafOfModules.toSheaf W.ringCatSheaf).map a) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis hb
    intro U
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (image_bijective v s h a ha U)
  have hp : IsIso ((Scheme.Modules.toPresheaf W).map a) := by
    change IsIso ((sheafToPresheaf _ AddCommGrpCat).map
      ((SheafOfModules.toSheaf W.ringCatSheaf).map a))
    infer_instance
  let _ : IsIso a := isIso_of_reflects_iso a (Scheme.Modules.toPresheaf W)
  exact asIso a

/-- A nonzero section of the dual cuts an actual effective Cartier divisor. -/
def inverseSectionIdealIso [IsIntegral W] [IsNoetherian W] (hl : HasUnitFrames L) (hs : s ≠ 0) :
    L ≅ ideal (inverseSectionIdeal s hl).subschemeι := by
  let _ := inverse_section_mono hl s hs
  exact sectionImageIdealIso _ s (fun U => by rw [Scheme.IdealSheafData.ker_subschemeι]; rfl)

end WP.NefFoundations
