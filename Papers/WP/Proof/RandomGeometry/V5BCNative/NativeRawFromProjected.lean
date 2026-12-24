import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRawProperLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualUntrimmedProperConvergence
import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteAreaClassLaw.FilledLocality
import Papers.WP.Proof.Probability.SequentialReadout

/-! The untrimmed whole-space weak limit on the original native supported
q-star source, using the projected convergence on the same physical marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
open Set Metric Filter MeasureTheory ProbabilityTheory WP.V5.MeasuredGeometry
open scoped Topology NNReal ENNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGluing RootPrefixGeometry
open QInfiniteRealization GraftRealizationProposal RootSourceAttachment
open InfiniteAreaClassLaw InfiniteGraftBorel
open WP.Probability.SpineClassicalProposal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Stage1 WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.CuspRelative
open WP.Geometry.HyperbolicModel hiding OrbitSurface
open WP.Geometry.HyperbolicCusps WP.V5.MeasuredGeometry.CompactProper WP.V5.MeasuredGeometry.CompactGlobal

private abbrev SLOrbit := WP.Geometry.HyperbolicModel.OrbitSurface
private abbrev nativeRawGroup (A : SupportedRealizations) (d : SupportedSeed) := (seedNativeLift A d).group

local instance (A : SupportedRealizations) (d : SupportedSeed) : DiscreteTopology (nativeRawGroup A d) :=
  CoherentLift.lift_discrete (Deck (seedNativeGroup A d)) (seedNativeLift A d)

local instance (A : SupportedRealizations) (d : SupportedSeed) : IsCancelSMul (nativeRawGroup A d) ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck (seedNativeGroup A d)) (seedNativeGroup A d).property.2
  exact CoherentLift.lift_free (Deck (seedNativeGroup A d)) (seedNativeLift A d)

private abbrev nativeRawRoot (A : SupportedRealizations) (d : SupportedSeed) :
    SLOrbit (nativeRawGroup A d) :=
  WP.Geometry.HyperbolicModel.OrbitSurface.projection (nativeRawGroup A d) (seedPoint d.val)

/-- The two actual rooted class descriptions of the original raw mark
agree, including the original area on the coherent lift. -/
theorem nativeGraftClass_eq_lifted_fullArea (C : QuotientClassicalGeometry)
    (A : SupportedRealizations) (d : SupportedSeed) :
    supportedGraftClass A d = toProperGHP (fullAreaProper (nativeRawGroup A d) (nativeRawRoot A d)) := by
  rw [supportedGraftClass_eq_native C A d (A d)]
  symm
  let G := seedNativeGroup A d
  let l := seedNativeLift A d
  let X := fullAreaProper (nativeRawGroup A d) (nativeRawRoot A d)
  let Y := quotientPointedAt C G (WP.V5.Local.Representation.projection G (seedPoint d.val))
  change toProperGHP X = toProperGHP Y
  let e : X ≃ᵢ Y := liftIsometryEquiv G l (C.geometry G)
  exact Quot.sound ⟨e,rfl,(actual_lift_area_preserving G l).map_eq⟩

/-- The original old-depth exclusion remains negligible along each real
cutoff tending to infinity, with the source measure fixed. -/
theorem tendsto_nativeDeep_seed_mass_of_real_cutoffs
    (A : SupportedRealizations) (μ : Measure SupportedSeed) [IsFiniteMeasure μ]
    (d : ℕ → ℝ) (h : Tendsto d atTop atTop) :
    Tendsto (fun n => μ (nativeShallowSeeds A (d n))ᶜ) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun c hc => Eventually.of_forall (fun _ => hc.trans_le bot_le),?_⟩
  intro b hb
  obtain ⟨m,hm⟩ := ((tendsto_native_deep_seed_mass_zero A μ).eventually (Iio_mem_nhds hb)).exists
  filter_upwards [h.eventually_ge_atTop (m:ℝ)] with n hn
  exact (measure_mono (compl_subset_compl.mpr (fun s hs =>
    groupRootDepthCore_mono (nativeRawGroup A s) hn hs))).trans_lt hm

/-- On the literal supported native source, convergence of the original
projected law yields precisely the original full-area local GP law. -/
theorem actual_native_untrimmed_weak_of_projected
    (C : QuotientClassicalGeometry) (A : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (hEscape : ∀ᵐ w ∂S.probability, ∀ M : ℝ, ∃ k : ℕ, trajectoryLabel w.val k < M)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop)
    (ν : ProbabilityMeasure ProperGHP)
    (hProb : ∀ n, IsProbabilityMeasure (nativeScaledProjectedProperLaw A S (L n)⁻¹
      (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal)) :
    let proj (n : ℕ) : ProbabilityMeasure ProperGHP :=
      ⟨nativeScaledProjectedProperLaw A S (L n)⁻¹ (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,hProb n⟩
    Tendsto proj atTop (𝓝 ν) →
    let raw (n : ℕ) : ProbabilityMeasure ProperGP :=
      ⟨nativeScaledRawProperLaw A S (L n)⁻¹ (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,
        nativeScaledRawProperLaw_probability C A S hEscape _ _ _⟩
    Tendsto raw atTop (𝓝 (ν.map properGHPToGP)) := by
  intro proj hProj
  let _ : MetricSpace ProperGHP := properClassMetric
  let _ : MetricSpace ProperGP := properGPClassMetric
  let D := nativeProjectedReadout A
  let μ := supportedSeedLaw S
  let P₀ : ProbabilityMeasure SupportedSeed := ⟨μ,supportedSeedLaw_probability S hEscape⟩
  let W (n : ℕ) (d : SupportedSeed) : ProperPointedMeasured :=
    scaledFullAreaProper (nativeRawGroup A d) (nativeRawRoot A d) (L n) (hL n)
  let V (n : ℕ) (d : SupportedSeed) : ProperPointedMeasured :=
    scaleProper (L n)⁻¹ (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal (D.properSpace d)
  let X (n : ℕ) (d : SupportedSeed) := toProperGHP (V n d)
  let Y (n : ℕ) (d : SupportedSeed) := toProperGP (W n d)
  let g (n : ℕ) := properGHPToGP ∘ properGHPRescale (L n)⁻¹ (inv_pos.mpr (hL n))
    ((vWP*(L n)^4)⁻¹).toNNReal
  have hG (n : ℕ) : Measurable (g n) :=
    continuous_properGHPToGP.measurable.comp (measurable_properGHPRescale _ _ _)
  have hY (n : ℕ) : Y n = g n ∘ supportedGraftClass A := by
    funext d
    change toProperGP (W n d) = g n (supportedGraftClass A d)
    rw [nativeGraftClass_eq_lifted_fullArea C]
    rfl
  have hYmeas (n : ℕ) : Measurable (Y n) :=
    hY n ▸ (hG n).comp (measurable_supportedGraftClass C A)
  have hXmeas (n : ℕ) : Measurable (X n) := D.measurable_scaled_properClass _ _ _
  let G (n : ℕ) := nativeShallowSeeds A (L n + Real.log capCircumference)
  have hDepth : Tendsto (fun n => L n + Real.log capCircumference) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ hScale
  have hBad : Tendsto (fun n => P₀.toMeasure (G n)ᶜ) atTop (𝓝 0) := by
    exact tendsto_nativeDeep_seed_mass_of_real_cutoffs A P₀.toMeasure _ hDepth
  have hXlaw (n : ℕ) : P₀.map (X n) = proj n :=
    Subtype.ext rfl
  have hP := @WP.Probability.probability_tendsto_of_sequential_readout
    ProperGHP inferInstance inferInstance inferInstance
    ProperGP inferInstance inferInstance inferInstance (fun _ => SupportedSeed) (fun _ => inferInstance)
    (fun _ => P₀) X Y hXmeas hYmeas G hBad ν properGHPToGP
    continuous_properGHPToGP.measurable (by simpa only [hXlaw] using hProj)
    (by
      intro k hk ω hω x hXLim
      let Z : ProperPointedMeasured := Quot.out x
      have hZ : toProperGHP Z = x := Quot.out_eq x
      have hI : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
      have hGHP : Tendsto (fun j => localGHP (V (k j) (ω j)) Z) atTop (𝓝 0) := by
        rw [← hZ] at hXLim
        apply (tendsto_iff_dist_tendsto_zero.mp hXLim).congr
        intro j
        change localGHPDistance (toProperGHP (V (k j) (ω j))) (toProperGHP Z) = _
        exact ProperZero.properGHP_representative_inf_eq (V (k j) (ω j)) Z
      obtain h := actual_untrimmed_localGP_of_projected_GHP
        (fun j => nativeRawGroup A (ω j)) (fun j => nativeRawRoot A (ω j))
        (fun j => D.projectionMap (ω j))
        (fun j => actual_unit_projector_measurable _ _ (D.canonical (ω j)))
        (fun j => D.canonical (ω j)) (fun j => D.closedCore (ω j)) (fun j => D.locallyFinite (ω j))
        (fun j => L (k j)) (fun j => hL (k j)) (hScale.comp hI) Z
        (Eventually.of_forall fun j => by
          have hD := (actual_unit_projector_depth_le_iff_original_core (nativeRawGroup A (ω j))
            (D.projectionMap (ω j)) (D.canonical (ω j)) (L (k j)) (hL (k j)).le
            (nativeRawRoot A (ω j))).mpr (hω j)
          rw [←div_eq_inv_mul,div_le_iff₀ (hL (k j)),one_mul]
          exact hD) hGHP
      rw [←hZ,properGHPToGP_mk]
      apply tendsto_iff_dist_tendsto_zero.mpr
      apply h.congr
      intro j
      change _ = localGPDistance (toProperGP (W (k j) (ω j))) (toProperGP Z)
      exact (ProperGPSupport.properGP_representative_inf_eq (W (k j) (ω j)) Z).symm)
  intro raw
  have hLaw (n : ℕ) : P₀.map (Y n) = raw n := by
    apply Subtype.ext
    change μ.map (Y n) = nativeScaledRawProperLaw A S (L n)⁻¹ _ _
    rw [hY n,nativeScaledRawProperLaw,infiniteClassLaw,
      Measure.map_map (hG n) (measurable_supportedGraftClass C A)]
  simpa only [hLaw] using hP

end WP.V5.Brownian.BC.WPQStarClassCoupling
