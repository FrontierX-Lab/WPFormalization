import Papers.WP.Proof.Local.SurfaceRooting.ConjugatedCounts
import Papers.WP.Proof.Local.BallBorel.ClassicalTopology

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Topology TopologicalSpace
open scoped ENNReal
namespace WP.V5.Local.SurfaceRooting
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral

/-- Exact preimage of a Borel miss event for the actual read subgroup. -/
theorem measurable_preimage_read_miss (s : Set PSL2) (hs : MeasurableSet s) :
    MeasurableSet ((fun p : SurfaceGroup × PSL2 => (reframedSurface p.1 p.2).val) ⁻¹' miss s) := by
  have hm := (measurableSet_singleton 0).preimage (measurable_conjugatedCount s hs)
  convert hm using 1
  ext p
  exact (conjugatedCount_zero_iff p s hs).symm

theorem measurable_preimage_read_hit (s : Set PSL2) (hs : MeasurableSet s) :
    MeasurableSet ((fun p : SurfaceGroup × PSL2 => (reframedSurface p.1 p.2).val) ⁻¹' hit s) := by
  have he : (fun p : SurfaceGroup × PSL2 => (reframedSurface p.1 p.2).val) ⁻¹' hit s =
      ((fun p : SurfaceGroup × PSL2 => (reframedSurface p.1 p.2).val) ⁻¹' miss s)ᶜ := by
    ext p
    simp only [mem_preimage,hit,miss,mem_ofPred_eq,mem_compl_iff,
      Set.not_disjoint_iff_nonempty_inter]
  rw [he]
  exact (measurable_preimage_read_miss s hs).compl

/-- TRUE joint Borel actual Chabauty subgroup map, with no source field,
measurable selector, alternate σ-algebra or configuration-valued substitute. -/
theorem measurable_readState [SecondCountableTopology SubgroupState] :
    Measurable (fun p : SurfaceGroup × PSL2 => (reframedSurface p.1 p.2).val) := by
  let mSource : MeasurableSpace (SurfaceGroup × PSL2) := inferInstance
  have hb : (inferInstance : MeasurableSpace SubgroupState)=
      MeasurableSpace.generateFrom chabautySubbasis := borel_eq_generateFrom_of_subbasis rfl
  have hm : @Measurable (SurfaceGroup × PSL2) SubgroupState inferInstance
      (MeasurableSpace.generateFrom chabautySubbasis)
      (fun p => (reframedSurface p.1 p.2).val) := by
    apply measurable_generateFrom
    rintro S (⟨U,hU,rfl⟩ | ⟨K,hK,rfl⟩)
    · exact measurable_preimage_read_hit U hU.measurableSet
    · exact measurable_preimage_read_miss K hK.isClosed.measurableSet
  exact Eq.mp (congrArg (fun m : MeasurableSpace SubgroupState =>
    @Measurable (SurfaceGroup × PSL2) SubgroupState mSource m
      (fun p => (reframedSurface p.1 p.2).val)) hb.symm) hm

/-- The codomain is the EXISTING actual SurfaceGroup subtype with its
induced measurable space, including the true discrete/torsionfree proof. -/
theorem measurable_reframedSurface :
    Measurable (fun p : SurfaceGroup × PSL2 => reframedSurface p.1 p.2) := by
  let := BallBorel.ClassicalTopology.secondCountableSubgroupState
  exact measurable_readState.subtype_mk

/-- Same actual source group read at the original area-angle frame. -/
theorem measurable_coordinateSurface :
    Measurable (fun p : SurfaceGroup × (UpperHalfPlane × ℝ) =>
      reframedSurface p.1 (modelFrame p.2)) := by
  exact measurable_reframedSurface.comp
    (measurable_fst.prodMk (continuous_modelFrame.measurable.comp measurable_snd))

end WP.V5.Local.SurfaceRooting
