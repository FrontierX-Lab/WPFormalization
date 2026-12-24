import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledDistanceClosure
import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteAreaClassLaw.FilledTopology
import Papers.WP.Proof.Local.ConformalWitness.NativeBrownianCriterion
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-! Transfer of parabolic class information to the native BC filling,
and the Green criterion on the old surface underlying that same filling. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot GraftRealizationProposal InfiniteGraftBorel InfiniteAreaClassLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Stage1
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.AnchoredHull

local instance nativeLiftDiscrete (R : SupportedRealizations) (d : SupportedSeed) :
    DiscreteTopology (seedNativeLift R d).group :=
  CoherentLift.lift_discrete (Deck (seedNativeGroup R d)) (seedNativeLift R d)

local instance nativeLiftFree (R : SupportedRealizations) (d : SupportedSeed) :
    IsCancelSMul (seedNativeLift R d).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck (seedNativeGroup R d))
    (seedNativeGroup R d).property.2
  exact CoherentLift.lift_free (Deck (seedNativeGroup R d)) (seedNativeLift R d)

/-- The actual native filled class is measurable independently of the finite WP source. -/
theorem measurable_native_filled_class (C : QuotientClassicalGeometry)
    (R : SupportedRealizations) :
    Measurable (fun d : SupportedSeed => toProperGHP (nativeFilledPointed R d)) := by
  have h := measurable_groupFilledAt_I_of_polygon_reverse (TopologicalSpace.denseSeq ℍ)
    (fun Γ l z w => groupCountablePolygonCost_le_intrinsicEDist Γ l _
      (TopologicalSpace.denseRange_denseSeq ℍ) z w)
  exact measurable_groupFilledAt_of_normalized C h (seedNativeGroup R)
    (measurable_actualGroup_family (fun d : SupportedSeed => d.val) measurable_subtype_coe R)
    (seedNativeLift R) (fun d => seedPoint d.val) (measurable_seedPoint.comp measurable_subtype_coe)

/-- A parabolic class conclusion about the native law concerns the exact
rooted metric-area space of its native code almost surely. -/
theorem native_filled_parabolic_class_ae (C : QuotientClassicalGeometry)
    (R : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (hParabolic : ∀ᵐ c ∂nativeFilledClassLaw R S, ParabolicClass c) :
    ∀ᵐ d ∂supportedSeedLaw S, ParabolicClass (toProperGHP (nativeFilledPointed R d)) :=
  ae_of_ae_map (measurable_native_filled_class C R).aemeasurable hParabolic

/-- The representative in the parabolic class gives an actual
homeomorphism from the native physical filling, via the rooted isometry. -/
theorem native_filled_homeomorphic_to_plane_or_punctured_plane_ae
    (C : QuotientClassicalGeometry) (R : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (hParabolic : ∀ᵐ c ∂nativeFilledClassLaw R S, ParabolicClass c) :
    ∀ᵐ d ∂supportedSeedLaw S,
      Nonempty (nativeFilledPointed R d ≃ₜ ℂ) ∨
        Nonempty (nativeFilledPointed R d ≃ₜ puncturedPlane) := by
  filter_upwards [native_filled_parabolic_class_ae C R S hParabolic] with d hd
  obtain ⟨Y,hClass,G,hType⟩ := hd
  let := G.charts
  obtain ⟨e,_,_⟩ := (ProperZero.proper_quotient_relation_bridges (nativeFilledPointed R d) Y).1.mp
    hClass.symm
  rcases hType with h | h
  · obtain ⟨h⟩ := h
    exact Or.inl ⟨e.toHomeomorph.trans h.toHomeomorph⟩
  · obtain ⟨h⟩ := h
    exact Or.inr ⟨e.toHomeomorph.trans h.toHomeomorph⟩

private theorem puncturedPlane_not_simplyConnected : ¬ SimplyConnectedSpace puncturedPlane := by
  intro h
  let : SimplyConnectedSpace {z : ℂ // z ≠ 0} := h
  let π : ℂ → {z : ℂ // z ≠ 0} := fun z => ⟨z.exp,z.exp_ne_zero⟩
  have hπ : IsCoveringMap π := Complex.isCoveringMap_exp
  have hLocal : LocallyPathConnectedSpace {z : ℂ // z ≠ 0} := isOpen_ne.locallyPathConnectedSpace
  let := hLocal
  obtain ⟨F,⟨hF₀,hF⟩,_⟩ := hπ.existsUnique_continuousMap_lifts
    (ContinuousMap.id _) (π 0) 0 rfl
  have hInverse : (F : _ → ℂ) ∘ π = id := by
    apply hπ.eq_of_comp_eq (F.continuous.comp hπ.continuous) continuous_id _ 0
    · exact hF₀
    · funext z
      exact congrFun hF (π z)
  let w : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hw : w ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hSame : π w = π 0 := by
    apply Subtype.ext
    exact Complex.exp_two_pi_mul_I.trans Complex.exp_zero.symm
  exact hw ((congrFun hInverse w).symm.trans ((congrArg F hSame).trans (congrFun hInverse 0)))

/-- On a simply connected native filling the parabolic GHP class forces
the topology of the plane on that same physical carrier. -/
theorem native_filled_homeomorphic_to_plane_ae
    (C : QuotientClassicalGeometry) (R : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (hParabolic : ∀ᵐ c ∂nativeFilledClassLaw R S, ParabolicClass c) :
    ∀ᵐ d ∂supportedSeedLaw S, Nonempty (nativeFilledPointed R d ≃ₜ ℂ) := by
  filter_upwards [native_filled_homeomorphic_to_plane_or_punctured_plane_ae C R S hParabolic]
    with d hType
  rcases hType with h | h
  · exact h
  · obtain ⟨e⟩ := h
    exact (puncturedPlane_not_simplyConnected
      (e.toHomotopyEquiv.simplyConnectedSpace_iff.mp (native_filled_simplyConnected R d))).elim

/-- Ordinary conformal recognition of a plane under an isometry of
positive continuous conformal length metrics. An orientation-reversing
isometry is corrected by complex conjugation in the plane. -/
def ConformalPlaneIsometryRecognition : Prop :=
  ∀ (X Y : ProperPointedMeasured) (GX : ConformalRealization X)
    (GY : ConformalRealization Y), (X ≃ᵢ Y) →
    (letI := GY.charts; Nonempty (Y ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ ℂ)) →
    (letI := GX.charts; Nonempty (X ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ ℂ))

/-- Pointwise recognition on the analytic atlas of the same physical
filling. Simple connectedness excludes the punctured-plane case. -/
theorem native_filled_conformal_plane_of_parabolic_class
    (R : SupportedRealizations) (d : SupportedSeed)
    (hRecognition : ConformalPlaneIsometryRecognition)
    (hd : ParabolicClass (toProperGHP (nativeFilledPointed R d))) :
    Nonempty (FilledPoint (seedNativeLift R d).group ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ ℂ) := by
  obtain ⟨Y,hClass,G,hType⟩ := hd
  let := G.charts
  obtain ⟨e,_,_⟩ := (ProperZero.proper_quotient_relation_bridges (nativeFilledPointed R d) Y).1.mp
    hClass.symm
  rcases hType with h | h
  · exact hRecognition (nativeFilledPointed R d) Y (nativeFilledConformalRealization R d) G e h
  · obtain ⟨h⟩ := h
    let u := e.toHomeomorph.trans h.toHomeomorph
    exact (puncturedPlane_not_simplyConnected
      (u.toHomotopyEquiv.simplyConnectedSpace_iff.mp (native_filled_simplyConnected R d))).elim

/-- The same pointwise conformal recognition applies to the original
native law through its actual measured class map. -/
theorem native_filled_conformal_plane_ae_of_parabolic_class
    (C : QuotientClassicalGeometry) (R : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (hRecognition : ConformalPlaneIsometryRecognition)
    (hParabolic : ∀ᵐ c ∂nativeFilledClassLaw R S, ParabolicClass c) :
    ∀ᵐ d ∂supportedSeedLaw S,
      Nonempty (FilledPoint (seedNativeLift R d).group ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ ℂ) := by
  filter_upwards [native_filled_parabolic_class_ae C R S hParabolic] with d hd
  exact native_filled_conformal_plane_of_parabolic_class R d hRecognition hd

/-- Once the actual native filling is a conformal plane, the Brownian
motion on its own old complete hyperbolic quotient is recurrent from
every old starting point. The Green dichotomy is ordinary Brownian input. -/
theorem native_filled_brownian_recurrent_ae_of_same_plane
    (R : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (hPlane : ∀ᵐ d ∂supportedSeedLaw S,
      Nonempty (FilledPoint (seedNativeLift R d).group ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ ℂ))
    (hBrownian : ∀ d : SupportedSeed, ∃ B : NativeBrownianLaw (seedNativeLift R d).group,
      NativeBrownianGreenDichotomy (seedNativeLift R d).group B) :
    ∃ B : ∀ d : SupportedSeed, NativeBrownianLaw (seedNativeLift R d).group,
      ∀ᵐ d ∂supportedSeedLaw S, NativeBrownianRecurrent (seedNativeLift R d).group (B d) := by
  choose B hGreen using hBrownian
  refine ⟨B,?_⟩
  filter_upwards [hPlane] with d hd
  exact actual_brownian_recurrent_of_filled_plane (seedNativeLift R d).group (B d) (hGreen d) hd

/-- The original native old hyperbolic quotient is Brownian recurrent
once the NPS support argument yields the parabolic native filled law. -/
theorem native_filled_brownian_recurrent_ae_of_parabolic_class
    (C : QuotientClassicalGeometry) (R : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (hRecognition : ConformalPlaneIsometryRecognition)
    (hParabolic : ∀ᵐ c ∂nativeFilledClassLaw R S, ParabolicClass c)
    (hBrownian : ∀ d : SupportedSeed, ∃ B : NativeBrownianLaw (seedNativeLift R d).group,
      NativeBrownianGreenDichotomy (seedNativeLift R d).group B) :
    ∃ B : ∀ d : SupportedSeed, NativeBrownianLaw (seedNativeLift R d).group,
      ∀ᵐ d ∂supportedSeedLaw S, NativeBrownianRecurrent (seedNativeLift R d).group (B d) :=
  native_filled_brownian_recurrent_ae_of_same_plane R S
    (native_filled_conformal_plane_ae_of_parabolic_class C R S hRecognition hParabolic) hBrownian

end WP.V5.Brownian.BC.WPQStarClassCoupling
