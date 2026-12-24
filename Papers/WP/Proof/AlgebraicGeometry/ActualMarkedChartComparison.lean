import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePoleChartRegular
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedChartDivisibility
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeMorphismRestrictBaseChange

/-! Extend a finite comparison across a marked point using the actual
quotient of the reciprocal chart and an affine pole on the source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S X Y : Scheme.{0}} [X.IsSeparated] [IsLocallyNoetherian Y]
    {σ : S ⟶ X} [IsClosedImmersion σ] {W : X.Opens} (s : ActualMarkSimplePole σ W)
    {A K : Type} [CommRing A] [CommRing K]

set_option maxHeartbeats 2200000 in
-- Use a literal spectrum for the base change to the reciprocal chart.
include s in
/-- No premise about the ideal on the source chart is needed: divisibility
follows from the lift of the original marking and regularity from the pole. -/
theorem actualMarkedChartComparison (f : X ⟶ Y) [IsFinite f] (U : Y.Opens)
    (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j] (t : A)
    (hU : IsIso (f ∣_ U)) (hj : j ⁻¹ᵁ U = PrimeSpectrum.basicOpen t)
    (hV : (f ⁻¹ᵁ j.opensRange) ⊓ actualSectionComplement σ ≤ f ⁻¹ᵁ U)
    (z : Spec (CommRingCat.of K) ⟶ X) (ε : A →+* K)
    (he : z ≫ f = Spec.map (CommRingCat.ofHom ε) ≫ j) (hk : ∀ a, ε a = 0 ↔ t ∣ a) :
    IsIso (f ∣_ j.opensRange) := by
  let _ : IsNoetherianRing A := (isLocallyNoetherian_Spec (R := CommRingCat.of A)).mp
    (LocallyOfFiniteType.isLocallyNoetherian j)
  let T := pullback f j
  let _ : IsAffine T := isAffine_of_isAffineHom (pullback.snd f j)
  let e := T.isoSpec
  let v := e.inv ≫ pullback.fst f j
  let _ : IsOpenImmersion v := by unfold v; infer_instance
  let _ : IsAffineHom v := by
    let u := specZIsTerminal.from X
    let _ : IsAffineHom (v ≫ u) := inferInstance
    exact IsAffineHom.of_comp v u
  let φ := (Spec.preimage (e.inv ≫ pullback.snd f j)).hom
  let g := Spec.map (CommRingCat.ofHom φ)
  have hg : g = e.inv ≫ pullback.snd f j := Spec.map_preimage _
  have hw : g ≫ j = v ≫ f := by
    rw [hg,Category.assoc,← pullback.condition,← Category.assoc]
  have hv : f ⁻¹ᵁ j.opensRange = v.opensRange := by
    dsimp only [v]
    rw [Scheme.Hom.opensRange_comp_of_isIso,
      Scheme.Hom.opensRange_pullbackFst]
  have H : IsPullback g v j f := IsOpenImmersion.isPullback g v j f hw.symm hv
  have hreg : IsLeftRegular (φ t) := by
    apply s.regular_of_open v
    have hgt : g ⁻¹ᵁ j ⁻¹ᵁ U = PrimeSpectrum.basicOpen (φ t) := by
      rw [hj]
      exact SpecMap_preimage_basicOpen (CommRingCat.ofHom φ) t
    rw [← hgt, ← Scheme.Hom.comp_preimage, hw]
    intro x hx
    exact hV ⟨by rw [hv]; exact Set.mem_range_self _, hx⟩
  let m := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t)))
  have hres : IsIso (pullback.snd g m) := by
    apply (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _) (morphismRestrictOpensRange g m)).mp
    have hm : m.opensRange = j ⁻¹ᵁ U := by
      rw [hj]
      exact Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) t
    rw [hm]
    exact actualMorphismRestrict_isIso_of_isPullback H U hU
  let a := H.lift (Spec.map (CommRingCat.ofHom ε)) z he.symm
  have hIso : IsIso g := actualMarkedChart_isIso φ t a ε (H.lift_fst _ _ _) hk hreg hres
  have h' : IsIso (pullback.snd f j) := by
    rw [show pullback.snd f j = e.hom ≫ g by rw [hg,Iso.hom_inv_id_assoc]]
    infer_instance
  exact (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
    (morphismRestrictOpensRange f j)).mpr h'

end WP.AlgebraicGeometry.MarkedCurves
