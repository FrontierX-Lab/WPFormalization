import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodySmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFieldFibres
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizationSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedStableLogarithmicDegreeBound
import Papers.WP.Proof.AlgebraicGeometry.ActualIrreducibleSelectedMarkStability

/-! Stable marked models of the punctured normalization components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

variable (q : X ⟶ k₀) [SmoothOfRelativeDimension 1 q]
    (P : PrestableFieldFibre q g) (a : Point X) (ha : a ≫ q = 𝟙 _)

theorem smooth_fibres : HasActualNodalFieldFibres q := by
  intro K _ y x
  left
  exact ⟨_,𝟙 _,inferInstance,x,rfl,by
    rw [Category.id_comp]
    exact MorphismProperty.pullback_snd _ _ (inferInstanceAs (SmoothOfRelativeDimension 1 q))⟩

include ha P in
theorem field_extension {K : Type} [Field K] (y : pt K ⟶ k₀) :
    PrestableFieldFibre (pullback.snd q y) g := by
  let _ : IsProper q := P.proper
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  let _ : X.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let _ : Algebra ℂ K := (Spec.preimage y).hom.toAlgebra
  have hY : Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) = y := Spec.map_preimage y
  have H : IsPullback (pullback.fst q y) (pullback.snd q y) q
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ K))) := by
    rw [hY]
    exact IsPullback.of_hasPullback _ _
  let s := pullback.lift (y ≫ a) (𝟙 _) (show (y ≫ a) ≫ q = (𝟙 _) ≫ y by
    rw [Category.assoc,ha,Category.id_comp,Category.comp_id])
  let _ : Nonempty ↥(pullback q y) := ⟨s (IsLocalRing.closedPoint K)⟩
  let _ : IsIso (GroundSections.constants q) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr P.constants
  let _ : IsIso (GroundSections.constants (pullback.snd q y)) :=
    (groundConstants_fieldChange_isPushout H).isIso_inr_of_isIso
  exact ⟨inferInstance,actualProperNodalFieldFibre_dimension_eq_one q (smooth_fibres q) y,
    ConcreteCategory.bijective_of_isIso _,(nativeStructureH1_finite_fieldChange_iff H).mpr
      P.finiteH1,(nativeStructureH1_finrank_fieldChange H).trans P.genus,smooth_fibres q K y⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
