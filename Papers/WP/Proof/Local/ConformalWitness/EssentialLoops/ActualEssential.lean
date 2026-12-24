import Papers.WP.Proof.External.ArbitraryQuotientNullJordanDisk
import Papers.WP.Proof.Local.ConformalWitness.Neighborhoods.NativeLift
import Papers.WP.Proof.Geometry.CoherentSL.Lift
import Papers.WP.Proof.Geometry.SourceLoopStraightening.Transport
import Papers.WP.Proof.Critical.PantsClusterDiskTransport

/-! The exact generic C0 Jordan input is consumed on the SAME coherent-lift
quotient. The actual disk goes back through the original native isometry. -/

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.EssentialLoops

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.V5.Local.ConformalWitness.NonseparatingCurves WP.V5.Local.ConformalWitness.LoopSeparation
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Topology.SimpleLoopPrimitive WP.Topology.StandardOrientable

/-- The approved ordinary disk theorem and a proved literal no-disk conclusion
exclude the ORIGINAL based-null class on an arbitrary discrete/free SL quotient. -/
theorem sl_no_disk_not_null (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (WP.Geometry.HyperbolicModel.OrbitSurface Gamma)) (hs : f.Simple)
    (hnodisk : IsEmpty (DiskBoundedBy f)) : basedClass f ≠ 1 := by
  intro hn
  obtain ⟨D⟩ := OrdinaryNullJordan.null_simple_disk Gamma f hs hn
  exact hnodisk.false D


/-- Exact actual monodromy: a non-null original loop cannot have identity
endpoint in ANY genuine lift. This is independent of the ordinary Jordan leaf. -/
theorem sl_lift_endpoint_ne_one (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (WP.Geometry.HyperbolicModel.OrbitSurface Gamma))
    (hclass : basedClass f ≠ 1) (F : C(unitInterval, ℍ))
    (hF : WP.Geometry.HyperbolicModel.OrbitSurface.projection Gamma ∘ F = f.map)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0) : gamma ≠ 1 := by
  let g := WP.Geometry.HyperbolicModel.SubgroupLoops.projectedLoop Gamma F gamma hend
  have heq : g = f := by
    apply WP.Critical.ShortConfiguration.ClosedLoop.ext_map
    ext t
    exact congrFun hF t
  have hgclass : basedClass g ≠ 1 := by
    intro h
    exact hclass (heq ▸ h)
  have hm := WP.Geometry.HyperbolicModel.FreeLoops.basedClass_projectedLoop Gamma F gamma hend
  intro hgamma
  apply hgclass
  apply (WP.Geometry.HyperbolicModel.Loops.fundamentalGroupEquiv Gamma (F 0)).injective
  exact hm.trans ((congrArg MulOpposite.op hgamma).trans
    (WP.Geometry.HyperbolicModel.Loops.fundamentalGroupEquiv Gamma (F 0)).map_one.symm)

/-- The genuine original PSL quotient is unchanged. The existence of a real
coherent lift is the already approved arbitrary-group Culler input, not a new
free-SL premise or a finite-area/FG assumption. -/
theorem actual_no_disk_not_null (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (f : ClosedLoop (OrbitSurface Gamma)) (_hs : f.Simple)
      (_hnodisk : IsEmpty (DiskBoundedBy f)), basedClass f ≠ 1 := by
  let := nativeMetric Gamma
  intro f hs hnodisk hn
  let l : SL2Lift (Deck Gamma) := CoherentLift.classicalLift (Deck Gamma) Gamma.property.2
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Gamma) l
  let : IsCancelSMul l.group ℍ := CoherentLift.classicalLift_free (Deck Gamma) Gamma.property.2
  let e := nativeLiftIsometry Gamma l
  let g := WP.V5.Stage1.SourceLoops.mapLoop e.symm f
  have hgs : g.Simple := (WP.V5.Stage1.SourceLoops.mapLoop_simple_iff e.symm f).mpr hs
  have hgn : basedClass g = 1 := by
    change basedClass (mapLoop ⟨e.symm, e.symm.continuous⟩ f) = 1
    rw [← basedClass_map, hn, map_one]
    rfl
  obtain ⟨D⟩ := OrdinaryNullJordan.null_simple_disk l.group g hgs hgn
  let hback : C(WP.V5.Task2.CriticalMoving.Joint.SLQuotient Gamma l, OrbitSurface Gamma) :=
    ⟨e, e.continuous⟩
  let Dback := WP.Critical.PantsCluster.boundedDisk_mapOpenEmbedding hback
    e.toHomeomorph.isOpenEmbedding D
  have hloop : WP.Critical.PantsCluster.mapClosedLoop hback g = f := by
    apply WP.Critical.ShortConfiguration.ClosedLoop.ext_map
    ext t
    exact e.apply_symm_apply (f.map t)
  exact hnodisk.false (hloop ▸ Dback)

/-- The actual a0/b0 loops from the SAME genuine embedded handle pair are
both based-non-null in the WHOLE original quotient. All no-disk and Simple
facts are supplied by their actual complement proofs, not new interface fields. -/
theorem actual_handle_loops_not_null (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (K : Set (OrbitSurface Gamma)) (_hK : IsCompact K)
      (E : PairModel K {p | p.val ∈ frontier K} 1 1),
      basedClass (handleLoop K E loopA) ≠ 1 ∧ basedClass (handleLoop K E loopB) ≠ 1 := by
  let := nativeMetric Gamma
  intro K hK E
  have h := actual_handle_loops_exclude_disk_cusp Gamma K hK E
  exact ⟨actual_no_disk_not_null Gamma _ h.1 h.2.2.2.2.1.1,
    actual_no_disk_not_null Gamma _ h.2.1 h.2.2.2.2.2.1⟩

end WP.V5.Local.ConformalWitness.EssentialLoops
