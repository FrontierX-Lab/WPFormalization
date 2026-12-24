import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteAreaClassLaw.FilledPointed
import Papers.WP.Proof.Geometry.ActualFilledNormal.NativeFilledClassEquality
import Papers.WP.Proof.Local.SurfaceRooting.CuspOccupation

/-! Exact old class and cusp-depth readouts for the same completed native
BC seeds. The exceptional old-depth event itself has a Borel definition. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Brownian.BC.InfiniteAreaClassLaw
open Common VertexRoot GraftRealizationProposal InfiniteGraftBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.FN WP.V5.Local.TupleIntegral WP.V5.Local.BallBorel WP.V5.Local.SurfaceRooting
open WP.V5.Stage1
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ActualFilledNormal
open WP.V5.MeasuredGeometry WP.Geometry.HyperbolicCusps

local instance seedFilledLiftDiscrete (R : SupportedRealizations) (d : SupportedSeed) :
    DiscreteTopology (seedNativeLift R d).group :=
  CoherentLift.lift_discrete (Deck (seedNativeGroup R d)) (seedNativeLift R d)

local instance seedFilledLiftFree (R : SupportedRealizations) (d : SupportedSeed) :
    IsCancelSMul (seedNativeLift R d).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck (seedNativeGroup R d)) (seedNativeGroup R d).property.2
  exact CoherentLift.lift_free (Deck (seedNativeGroup R d)) (seedNativeLift R d)

/-- The original old depth cutoff on the actual root of each completed BC
seed, in its actual coherent lift. -/
def nativeShallowSeeds (R : SupportedRealizations) (τ : ℝ) : Set SupportedSeed :=
  {d | WP.Geometry.HyperbolicModel.OrbitSurface.projection (seedNativeLift R d).group (seedPoint d.val) ∈
    groupRootDepthCore (seedNativeLift R d).group τ}

/-- For the actual native seed the exceptional set is literally the already
measurable strict old parabolic window, with the paper's depth parameter. -/
theorem native_deep_seed_iff_original_root_window (R : SupportedRealizations) (τ : ℝ)
    (d : SupportedSeed) :
    d ∉ nativeShallowSeeds R τ ↔
      graftRootedHolonomyState (R d) ∈ shortParabolicRootEvent (2*rootDepthParameter τ) := by
  let G := seedNativeGroup R d
  let l := seedNativeLift R d
  let o := seedPoint d.val
  let q := modelFrame (o,0)
  change WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group o ∉
    groupRootDepthCore l.group τ ↔
      (reframedSurface G q).val ∈ shortParabolicRootEvent (2*rootDepthParameter τ)
  rw [old_root_not_in_groupDepthCore_iff l.group, reframe_cusp_event_iff_lift_at G l q o
    (modelFrame_smul_I (o,0))]
  exact primitive_short_parabolic_iff_short_parabolic l.group o (2*rootDepthParameter τ)

/-- The small exceptional old-depth events used when passing the old exact
couplings through the actual filled operation are genuine Borel events. -/
theorem measurableSet_nativeShallowSeeds (R : SupportedRealizations) (τ : ℝ) :
    MeasurableSet (nativeShallowSeeds R τ) := by
  have hG := measurable_actualRootedState_family
    (fun d : SupportedSeed => d.val) measurable_subtype_coe R
  have h := (measurableSet_shortParabolicRootEvent (2*rootDepthParameter τ)).preimage hG
  have he : nativeShallowSeeds R τ =
      (fun d : SupportedSeed => graftRootedHolonomyState (R d)) ⁻¹'
        (shortParabolicRootEvent (2*rootDepthParameter τ))ᶜ := by
    ext d
    change d ∈ nativeShallowSeeds R τ ↔
      graftRootedHolonomyState (R d) ∉ shortParabolicRootEvent (2*rootDepthParameter τ)
    classical
    have hd := not_congr (native_deep_seed_iff_original_root_window R τ d)
    simpa only [not_not] using hd
  rw [he,preimage_compl]
  exact h.compl

/-- The probability of the native old deep-root exclusion vanishes along
integer depth cutoffs under any finite measure on the original seeds. -/
theorem tendsto_native_deep_seed_mass_zero (R : SupportedRealizations)
    (μ : Measure SupportedSeed) [IsFiniteMeasure μ] :
    Tendsto (fun n : ℕ => μ (nativeShallowSeeds R n)ᶜ) atTop (𝓝 0) := by
  let A (n : ℕ) := (nativeShallowSeeds R n)ᶜ
  have hMeas (n : ℕ) : MeasurableSet (A n) := (measurableSet_nativeShallowSeeds R n).compl
  have hAnti : Antitone A := by
    intro m n hmn d hd hSmall
    exact hd (groupRootDepthCore_mono (seedNativeLift R d).group (by exact_mod_cast hmn) hSmall)
  have hEmpty : (⋂ n, A n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    let x := WP.Geometry.HyperbolicModel.OrbitSurface.projection (seedNativeLift R d).group (seedPoint d.val)
    obtain ⟨τ,_,hτ⟩ := exists_group_old_root_shallow (seedNativeLift R d).group x
    obtain ⟨n,hn⟩ := exists_nat_gt τ
    exact (mem_iInter.mp hd n)
      (groupRootDepthCore_mono (seedNativeLift R d).group hn.le hτ)
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hMeas n).nullMeasurableSet) hAnti
    ⟨0,measure_ne_top _ _⟩
  rw [hEmpty,measure_empty] at h
  exact h

/-- The whole original completed marked class depends only on the original
old class, rather than on the chosen native geometric realization. -/
theorem native_filled_class_eq_of_supported_old_class_eq (C : QuotientClassicalGeometry)
    (R E : SupportedRealizations) (d e : SupportedSeed)
    (h : supportedGraftClass R d = supportedGraftClass E e) :
    toProperGHP (nativeFilledPointed R d) = toProperGHP (nativeFilledPointed E e) := by
  rw [supportedGraftClass_eq_native C R d (R d),supportedGraftClass_eq_native C E e (E e)] at h
  exact group_filled_class_eq_of_native_old_class_eq C (seedNativeGroup R d) (seedNativeGroup E e)
    (seedNativeLift R d) (seedNativeLift E e) (seedPoint d.val) (seedPoint e.val) h

end WP.V5.Brownian.BC.InfiniteAreaClassLaw
