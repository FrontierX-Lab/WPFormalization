import Papers.WP.Proof.AlgebraicGeometry.ActualProperCurveConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualContractionChange
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedPoleStrip

/-! Separating marked sections over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.AffineH1 WP.Geometry.RelativeP1 ConicContraction
open Opposite

variable {K : Type} [Field K] (ρ : ℂ[X] →+* K)
local notation "P" => Spec (CommRingCat.of (Polynomial K))
local notation "L" => RelativeP1.Line ℂ K ρ
local notation "F" => BaseChange.Fibre ℂ K ρ
local notation "H" => RelativeP1.polynomialChart ℂ K ρ
local notation "C₀" => morphism ℂ K ρ false
local notation "W₀" => BaseChange.polynomialChart ℂ K ρ false
local notation "proj" => BaseChange.structureMorphism ℂ K ρ

theorem conic_constants : Function.Bijective (GroundSections.constants (proj)) := by
  have : IsProper (proj) :=
    MorphismProperty.pullback_snd _ _ (ProjectiveSmoothing.structureMorphism_proper ℂ)
  have : ConnectedSpace ↥(F) := GeneralFibreGlobal.fibre_connected ℂ K ρ
  have : IsReduced (F) := GeneralFibreReduced.fibre_reduced ℂ K ρ
  apply WP.AlgebraicGeometry.actualProperReducedConnected_constants _
    (SepTree.value (0 : K) ≫ W₀)
  rw [Category.assoc, BaseChange.polynomialChart_ground]
  exact SepTree.value_base _

set_option maxHeartbeats 1000000 in
-- The preimage of the finite chart and the unchanged pole meet along the Laurent chart.
/-- The actual contraction induces an isomorphism on functions over the affine axis. -/
theorem conic_strip {i : T ⟶ F} {p : T ⟶ P} (h : IsPullback i p (C₀) (H false)) :
    IsIso p.appTop := by
  have : IsOpenImmersion i := MorphismProperty.of_isPullback h.flip inferInstance
  let u := overlapMorphism K true
  let v := overlapMorphism K false
  have he : W₀ ≫ C₀ = H true := polynomial_morphism ℂ K ρ false false
  have hw : (u ≫ W₀) ≫ C₀ = v ≫ H false := by
    rw [Category.assoc, he]
    exact (overlap_isPullback ℂ K ρ).w
  let f := h.lift _ _ hw
  have hf : f ≫ p = v := h.lift_snd _ _ _
  have hg : IsPullback f u i (W₀) := by
    apply IsPullback.of_right _ (show f ≫ i = u ≫ W₀ from h.lift_fst _ _ _) h.flip
    rw [hf, he]
    exact (overlap_isPullback ℂ K ρ).flip
  refine pole_strip hg ?_ (conic_constants ρ).surjective p ?_ hf
  · intro x
    obtain ⟨b,z,hz⟩ := (twoChartCover ℂ K ρ).exists_eq (C₀ x)
    change Bool at b
    cases b
    · left
      exact (range_iff h x).mpr ⟨z, hz⟩
    right
    exact (range_iff (square ℂ K ρ false).flip x).mpr ⟨z,hz⟩
  rw [← over_base ℂ K ρ false, ← Category.assoc, h.w, Category.assoc,
    RelativeP1.polynomialChart_ground]
  rfl

/-- The same affine axis is acyclic on every flat affine refinement. -/
theorem conic_chart : ActualContractionAcyclicChart (C₀) (H false) := by
  have := proper ℂ K ρ false
  have h := IsPullback.of_hasPullback (C₀) (H false)
  apply chart_of_cohomology h (conic_strip ρ h)
  have ha := strip_acyclic ℂ K ρ (pullback.fst (C₀) (H false))
    (fun x => (range_iff h x).trans (strip_preimage ℂ K ρ false x))
  exact ha (𝟙 (Spec (CommRingCat.of K))) (𝟙 _) (pullback.fst (C₀) (H false) ≫ proj)
    (IsPullback.of_horiz_isIso (CommSq.mk (by rw [Category.id_comp,
    Category.comp_id])))


end WP.AlgebraicGeometry.MarkedCurves.SepTree
