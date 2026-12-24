import Papers.WP.Proof.External.ArbitraryQuotientEssentialAnnulus
import Papers.WP.Proof.Local.ConformalWitness.EssentialLoops.ActualEssential
import Papers.WP.Proof.Geometry.HyperbolicPositiveLength
import Papers.WP.Proof.Spectral.Huang.FullFillingTransport.LoopCuspTransport
import Papers.WP.Proof.Local.ConformalWitness.AnnulusTail.AnnulusGlue
import Papers.WP.Proof.Local.ConformalWitness.AnnulusTail.ActualHighEnd
import Papers.WP.Proof.Geometry.HyperbolicSimplePrimitive
import Papers.WP.Proof.Critical.ShortConfigurationRecordingLoopHomotopy

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.AnnulusTail

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry
open WP.Topology.SimpleLoopPrimitive
open WP.V5.Local.ConformalWitness.ParabolicLoops WP.V5.Local.ConformalWitness.CuspEscape
open WP.V5.Stage1.CollarInjectivity

/-- Converse monodromy on the SAME original loop; no non-nullness hypothesis
or ordinary null-loop disk result is required for a nonidentity endpoint. -/
theorem nonidentity_endpoint_basedClass_ne_one (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Gamma ∘ F = f.map)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0) (hne : gamma ≠ 1) :
    basedClass f ≠ 1 := by
  let g := SubgroupLoops.projectedLoop Gamma F gamma hend
  have heq : g = f := by
    apply WP.Critical.ShortConfiguration.ClosedLoop.ext_map
    ext t
    exact congrFun hF t
  have hm := FreeLoops.basedClass_projectedLoop Gamma F gamma hend
  intro hf
  have hg : basedClass g = 1 := heq.symm ▸ hf
  have hi : MulOpposite.op gamma = 1 := hm.symm.trans
    ((congrArg (Loops.fundamentalGroupEquiv Gamma (F 0)) hg).trans
      (Loops.fundamentalGroupEquiv Gamma (F 0)).map_one)
  exact hne (MulOpposite.op_injective hi)

/-- The ORIGINAL simple parabolic loop bounds a genuine proper end. One
consumption keeps the actual gamma/frame/signed period/Y, high tail, annulus
and whole pasted map together. The ONLY new ordinary leaf is generic annulus. -/
theorem simple_parabolic_actual_pasted_end (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hsimple : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : OrbitSurface.projection Gamma ∘ F = f.map)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0) (hne : gamma ≠ 1)
    (hpar : |Matrix.trace (gamma : SL(2, ℝ)).val| = 2) :
    ∃ (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
      (hform : inFrame P gamma = unipotent q ∨ inFrame P gamma = -unipotent q)
      (hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z))
      (Y : ℝ) (hY : cuspCutHeight q (1 / 8) ≤ Y)
      (_hgamma : gamma ∈ primitiveParabolics Gamma)
      (A : AnnulusBetween f (horizontalLoop Gamma gamma P q hact (Real.exp Y) (Real.exp_pos _))),
      let L := horizontalLoop Gamma gamma P q hact (Real.exp Y) (Real.exp_pos _)
      ∃ E : CuspEndBoundedBy L,
        E.map = highEndMap Gamma gamma P q hq hform Y hY ∧
        f.FreelyHomotopic L ∧ Disjoint f.trace (range E.map) ∧
        ∃ B : CuspEndBoundedBy f, B.map = annulusTailMap f L A E := by
  obtain ⟨P, q, hq, hform, hact, Y, hY, hgamma, _, hhom, _, hsimpleL, hdis, hesc, _⟩ :=
    simple_parabolic_representative_avoids_compact Gamma f hsimple F hF gamma hend hne hpar
      f.trace (isCompact_range f.map.continuous)
  let L := horizontalLoop Gamma gamma P q hact (Real.exp Y) (Real.exp_pos _)
  let E := highCuspEnd Gamma gamma hgamma P q hq hform hact Y hY
  have havoid : Disjoint f.trace (range E.map) := by
    apply Set.disjoint_left.mpr
    rintro x hxf ⟨p, rfl⟩
    apply hesc (signedCircle q hq p.1,
      ⟨Y + p.2.val, hY.trans (le_add_of_nonneg_right p.2.property)⟩)
      (le_add_of_nonneg_right p.2.property)
    exact hxf
  have hclass := nonidentity_endpoint_basedClass_ne_one Gamma f F hF gamma hend hne
  obtain ⟨A⟩ := OrdinaryEssentialAnnulus.essential_annulus Gamma f L hsimple hsimpleL
    hclass (Or.inl hhom) hdis
  let : ChartedSpace (ℝ × ℝ) (OrbitSurface Gamma) := orbitCharts Gamma
  exact ⟨P, q, hq, hform, hact, Y, hY, hgamma, A, E, rfl, hhom, havoid,
    gluedCuspEnd f L A E havoid, rfl⟩

/-- Direct original geometric conclusion, not a peripheral label or a new
field: all five original CuspEndBoundedBy obligations were proved above. -/
theorem simple_parabolic_bounds_cuspEnd (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hsimple : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : OrbitSurface.projection Gamma ∘ F = f.map)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0) (hne : gamma ≠ 1)
    (hpar : |Matrix.trace (gamma : SL(2, ℝ)).val| = 2) :
    Nonempty (CuspEndBoundedBy f) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, B, _⟩ :=
    simple_parabolic_actual_pasted_end Gamma f hsimple F hF gamma hend hne hpar
  exact ⟨B⟩

/-- No disk and no ACTUAL proper cusp end force the original metric-positive
class. The parabolic possibility is excluded by the OWN pasted end, not by
finite area, a numerical genus label or a trichotomy interface. -/
theorem sl_simple_no_disk_no_end_positive (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hs : f.Simple)
    (hd : IsEmpty (DiskBoundedBy f)) (he : IsEmpty (CuspEndBoundedBy f)) :
    f.PositiveHomotopyLength := by
  obtain ⟨F, gamma, hF, hend⟩ := FreeLoops.exists_deck_lift Gamma f
  have hn := WP.V5.Local.ConformalWitness.EssentialLoops.sl_no_disk_not_null Gamma f hs hd
  have hgamma := WP.V5.Local.ConformalWitness.EssentialLoops.sl_lift_endpoint_ne_one
    Gamma f hn F hF gamma hend
  have hge := FreeLoops.abs_trace_ge_two Gamma gamma
  have hne : |Matrix.trace (gamma : SL(2, ℝ)).val| ≠ 2 := by
    intro hp
    obtain ⟨E⟩ := simple_parabolic_bounds_cuspEnd Gamma f hs F hF gamma hend hgamma hp
    exact he.false E
  exact FreeLoops.positiveHomotopyLength_of_hyperbolic_lift Gamma f F hF gamma hend
    (lt_of_le_of_ne hge (Ne.symm hne))

end WP.V5.Local.ConformalWitness.AnnulusTail

namespace WP.V5.Local.ConformalWitness.ActualPositive

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.V5.Local.ConformalWitness.LoopSeparation WP.V5.Local.ConformalWitness.NonseparatingCurves
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Topology.StandardOrientable

/-- On the SAME actual effective PSL quotient, ordinary coherent lifting is
internal. Genuine disk/end transports exclude the omitted metric-zero classes. -/
theorem actual_simple_no_disk_no_end_positive (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (f : ClosedLoop (OrbitSurface Gamma)) (_hs : f.Simple)
      (_hd : IsEmpty (DiskBoundedBy f)) (_he : IsEmpty (CuspEndBoundedBy f)),
      f.PositiveHomotopyLength := by
  let := nativeMetric Gamma
  intro f hs hd he
  let l : SL2Lift (Deck Gamma) := CoherentLift.classicalLift (Deck Gamma) Gamma.property.2
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Gamma) l
  let : IsCancelSMul l.group ℍ := CoherentLift.classicalLift_free (Deck Gamma) Gamma.property.2
  let e := nativeLiftIsometry Gamma l
  let g := WP.V5.Stage1.SourceLoops.mapLoop e.symm f
  have hgs : g.Simple := (WP.V5.Stage1.SourceLoops.mapLoop_simple_iff e.symm f).mpr hs
  have hgd : IsEmpty (DiskBoundedBy g) := ⟨fun D => by
    let hback : C(WP.V5.Task2.CriticalMoving.Joint.SLQuotient Gamma l, OrbitSurface Gamma) :=
      ⟨e, e.continuous⟩
    let Db := WP.Critical.PantsCluster.boundedDisk_mapOpenEmbedding hback
      e.toHomeomorph.isOpenEmbedding D
    have hloop : WP.Critical.PantsCluster.mapClosedLoop hback g = f := by
      apply WP.Critical.ShortConfiguration.ClosedLoop.ext_map
      ext t
      exact e.apply_symm_apply (f.map t)
    exact hd.false (hloop ▸ Db)⟩
  have hge : IsEmpty (CuspEndBoundedBy g) := ⟨fun E => by
    let Eb := WP.V5.Spectral.FullFillingTransportProof.mapCuspEnd e.toHomeomorph g E
    have hloop : WP.V5.Spectral.FullFillingTransportProof.mapClosedLoop e.toHomeomorph g = f := by
      apply WP.Critical.ShortConfiguration.ClosedLoop.ext_map
      ext t
      exact e.apply_symm_apply (f.map t)
    exact he.false (hloop ▸ Eb)⟩
  have hp := WP.V5.Local.ConformalWitness.AnnulusTail.sl_simple_no_disk_no_end_positive
    l.group g hgs hgd hge
  exact (WP.V5.Stage1.SourceLoops.mapLoop_positiveHomotopyLength_iff e.symm f).mp hp

/-- Both original canonical handle loops are metric-positive in the WHOLE
original surface. All Simple/no-disk/no-end premises are internally supplied
by the proved actual complement geometry of this SAME compact embedded pair. -/
theorem actual_handle_loops_positive (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (K : Set (OrbitSurface Gamma)) (_hK : IsCompact K)
      (E : PairModel K {p | p.val ∈ frontier K} 1 1),
      (handleLoop K E loopA).PositiveHomotopyLength ∧
        (handleLoop K E loopB).PositiveHomotopyLength := by
  let := nativeMetric Gamma
  intro K hK E
  have h := actual_handle_loops_exclude_disk_cusp Gamma K hK E
  exact ⟨actual_simple_no_disk_no_end_positive Gamma _ h.1 h.2.2.2.2.1.1 h.2.2.2.2.1.2,
    actual_simple_no_disk_no_end_positive Gamma _ h.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩

end WP.V5.Local.ConformalWitness.ActualPositive
