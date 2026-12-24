import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeGraftUntrimmedGH
import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeRawFromProjected

/-! The untrimmed local GH obstruction on the actual infinite area-rooted
q-star law, with precisely its original surface and measurable ball map. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory GromovHausdorff
open scoped UpperHalfPlane MatrixGroups NNReal Topology

namespace WP.V5.Brownian.BC.InfiniteAreaClassLaw

open Common VertexRoot RootPrefixGeometry InfiniteGraftBorel StarFactor RootSourceAttachment
open QInfiniteRealization
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.QuotientClassBorel
open WP.V5.Local.Statements WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Joint WPQStarClassCoupling

local instance instMeasurableSpaceGHSpace_wPFormalization : MeasurableSpace GHSpace := borel GHSpace
local instance instBorelSpaceGHSpace_wPFormalization : BorelSpace GHSpace := ⟨rfl⟩

/-- The original closed ambient unit ball at scale `L⁻¹` with its measure
and root forgotten, after reading the actual whole proper class. -/
def untrimmedRawGHObservation (L : ℝ) (hL : 0 < L) (X : ProperGHP) : GHSpace :=
  compactGHPToGH (measuredBall (properGHPRescale L⁻¹ (inv_pos.mpr hL) 1 X) 1)

theorem measurable_untrimmedRawGHObservation (L : ℝ) (hL : 0 < L) :
    Measurable (untrimmedRawGHObservation L hL) := by
  let _ : MetricSpace CompactGHP := compactClassMetric
  exact continuous_compactGHPToGH.measurable.comp
    ((measurable_properClosedBall 1).comp (measurable_properGHPRescale _ _ _))

/-- Reading the supported source class and reading the original untrimmed
native quotient give the same compact metric ball, with every point kept. -/
theorem actual_qstar_untrimmed_gh_observation_eq_native (C : QuotientClassicalGeometry)
    (R : SupportedRealizations) (d : SupportedSeed) (L : ℝ) (hL : 0 < L) :
    untrimmedRawGHObservation L hL (supportedGraftClass R d) =
      nativeUntrimmedUnitBallGH (seedNativeGroup R d)
        (projection (seedNativeGroup R d) (seedPoint d.val)) L hL := by
  let Γ := seedNativeGroup R d
  let l := seedNativeLift R d
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let z := seedPoint d.val
  let o := projection Γ z
  have hroot : (liftEquiv Γ l).symm o = WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z := by
    apply (liftEquiv Γ l).injective
    rw [Equiv.apply_symm_apply]
    exact (liftForward_projection Γ l z).symm
  rw [untrimmedRawGHObservation,nativeGraftClass_eq_lifted_fullArea C R d,
    properGHPRescale_mk,measuredBall_mk_proved,←actual_untrimmed_gh_eq_native Γ l o L hL,hroot]
  rfl

/-- The original infinite q-star untrimmed balls escape every compact GH
family in probability. The same realized surfaces and roots are used in
both the pathwise packing and the measurable class law. -/
theorem actual_qstar_untrimmed_gh_compact_probability_zero (C : QuotientClassicalGeometry)
    (R : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop)
    (K : Set GHSpace) (hK : IsCompact K) :
    Tendsto (fun n => (infiniteClassLaw R S).real (untrimmedRawGHObservation (L n) (hL n) ⁻¹' K))
      atTop (𝓝 0) := by
  let μ := supportedSeedLaw S
  let : IsFiniteMeasure (infiniteStarLaw S) := by
    rw [←actual_complete_source_attachment_law S]
    let : IsProbabilityMeasure (S.probability : Measure (Spine (Real.pi/2))) := S.isProbability
    let := NativeLawClosure.native_infiniteCompleteDecorationLaw_probability
    infer_instance
  let : IsFiniteMeasure μ := ⟨by
    have h : (μ.map (Subtype.val : SupportedSeed → InfiniteStarSeed)) univ = μ univ := by
      rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ]
    have hMap := map_comap_subtype_coe measurableSet_seedSupport (infiniteStarLaw S)
    change ((infiniteStarLaw S).comap (Subtype.val : SupportedSeed → InfiniteStarSeed)).map
      Subtype.val = _ at hMap
    rw [←h,show μ = supportedSeedLaw S from rfl,supportedSeedLaw,hMap,
      Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top _ _)⟩
  let B (n : ℕ) (d : SupportedSeed) := untrimmedRawGHObservation (L n) (hL n) (supportedGraftClass R d)
  have hObs (n : ℕ) := measurable_untrimmedRawGHObservation (L n) (hL n)
  have hClass := measurable_supportedGraftClass C R
  have hRead (n : ℕ) : MeasurableSet {d | B n d ∈ K} :=
    ((hObs n).comp hClass) hK.isClosed.measurableSet
  have hEscape : ∀ᵐ d ∂μ, ∀ᶠ n in atTop, B n d ∉ K := by
    filter_upwards with d
    obtain ⟨L₀,_,hE⟩ := actual_qstar_sample_untrimmed_gh_escape_compact R d K hK
    filter_upwards [hScale.eventually_ge_atTop L₀] with n hn
    change untrimmedRawGHObservation (L n) (hL n) (supportedGraftClass R d) ∉ K
    rw [actual_qstar_untrimmed_gh_observation_eq_native C]
    exact hE (L n) hn (hL n)
  have h := compact_containment_probability_zero_of_ae_escape μ B K hRead hEscape
  apply h.congr'
  filter_upwards with n
  exact congrArg ENNReal.toReal (Measure.map_apply hClass ((hObs n) hK.isClosed.measurableSet)).symm

end WP.V5.Brownian.BC.InfiniteAreaClassLaw
