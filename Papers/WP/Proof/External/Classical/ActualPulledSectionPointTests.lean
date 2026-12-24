import Papers.WP.Proof.External.Classical.ActualTowerDescentOnClosedFlags

/-! A nonzero section remains nonzero at points above the test point.
The ideal of its zero scheme keeps the original inclusion map. -/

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


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


variable (t : T ⟶ W)

theorem pulled_section_apply (p : F ⟶ unit W) (U : W.Opens) (z : Γ(F, U)) :
    Scheme.Modules.Hom.app (pullInverseSection t p) (t ⁻¹ᵁ U)
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction t).unit.app F)
        U z) = t.app U (Scheme.Modules.Hom.app p U z) := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction t
  have h : A.homEquiv _ _ (unitPullbackIso t).hom =
      SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom :=
    Equiv.apply_symm_apply _ _
  have he := A.homEquiv_naturality_left p (unitPullbackIso t).hom
  rw [h] at he
  exact (congrArg (fun a => Scheme.Modules.Hom.app a U z) he).trans
    (unitCoefficient_app t U _)

theorem pulled_nonzero [IsClosedImmersion t] {p : F ⟶ unit W} {x : T}
    (h : DualSectionNonzeroAt p (t x)) :
    DualSectionNonzeroAt (pullInverseSection t p) x := by
  obtain ⟨U, hx, z, hz⟩ := h
  let A := Scheme.Modules.pullbackPushforwardAdjunction t
  let w := Scheme.Modules.Hom.app (A.unit.app F) U.val z
  refine ⟨⟨t ⁻¹ᵁ U.val, U.property.preimage t⟩, hx, w, ?_⟩
  apply (T.evaluation_ne_zero_iff_mem_basicOpen x _ _).mpr
  change x ∈ T.basicOpen (Scheme.Modules.Hom.app (pullInverseSection t p) (t ⁻¹ᵁ U.val)
    (Scheme.Modules.Hom.app (A.unit.app F) U.val z))
  rw [pulled_section_apply, ← Scheme.preimage_basicOpen]
  exact (W.evaluation_ne_zero_iff_mem_basicOpen (t x) hx _).mp hz

theorem ideal_inclusion_eq [IsIntegral W] [IsNoetherian W]
    (s : F ⟶ unit W) (hf : HasUnitFrames F) (hs : s ≠ 0) :
    (inverseSectionIdealIso s hf hs).hom ≫ inclusion (inverseSectionIdeal s hf).subschemeι = s :=
  kernel.lift_ι _ _ _

end GradedSections
end WP.NefFoundations
