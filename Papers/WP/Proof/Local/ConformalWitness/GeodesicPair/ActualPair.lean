import Papers.WP.Proof.Local.ConformalWitness.AnnulusTail.ActualPeripheral
import Papers.WP.Proof.Geometry.HyperbolicSimpleGeodesic

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.GeodesicPair

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.V5.Local.ConformalWitness.LoopSeparation WP.V5.Local.ConformalWitness.NonseparatingCurves
open WP.External.ShortLoopStraighteningGeometry WP.Topology.StandardOrientable
open WP.V5.Task2.CriticalMoving.Joint
open WP.External.HyperbolicPacking

/-- True minimum length is transported against ALL target loops by the
same isometry and its actual inverse. No minimum is assigned by definition. -/
theorem mapLoop_length_minimum {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (f : ClosedLoop X) (c : ℝ)
    (hmin : ∀ g : ClosedLoop X, f.UnorientedFreelyHomotopic g →
      ENNReal.ofReal c ≤ g.length) :
    ∀ g : ClosedLoop Y, (SourceLoops.mapLoop e f).UnorientedFreelyHomotopic g →
      ENNReal.ofReal c ≤ g.length := by
  intro g hg
  have h := SourceLoops.mapLoop_unoriented e.symm hg
  rw [SourceLoops.mapLoop_symm_mapLoop] at h
  simpa only [SourceLoops.mapLoop_length] using hmin _ h

/-- ONE actual lift/quotient isometry and TWO genuine primitive geodesics for
the SAME original handle. Every mapped curve lives on the original PSL
quotient/native metric, with whole original free homotopies and metric minima.
No mutual intersection, transverse-root or screen property is presumed. -/
theorem actual_handle_simple_geodesic_pair (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (K : Set (OrbitSurface Gamma)) (_hK : IsCompact K)
      (E : PairModel K {p | p.val ∈ frontier K} 1 1),
      ∃ (l : SL2Lift (Deck Gamma)) (hd : DiscreteTopology l.group)
        (hf : IsCancelSMul l.group ℍ),
        letI := hd
        letI := hf
        let e := nativeLiftIsometry Gamma l
        ∃ u v : PrimitiveAxis (WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.DeckGroup l.group) univ,
          let a := SourceLoops.mapLoop e (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group u)
          let b := SourceLoops.mapLoop e (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group v)
          a.FreelyHomotopic (handleLoop K E loopA) ∧
          b.FreelyHomotopic (handleLoop K E loopB) ∧ a.Simple ∧ b.Simple ∧
          a.length = ENNReal.ofReal u.period ∧ b.length = ENNReal.ofReal v.period ∧
          (∀ g : ClosedLoop (OrbitSurface Gamma), a.UnorientedFreelyHomotopic g →
            ENNReal.ofReal u.period ≤ g.length) ∧
          (∀ g : ClosedLoop (OrbitSurface Gamma), b.UnorientedFreelyHomotopic g →
            ENNReal.ofReal v.period ≤ g.length) ∧
          ∀ z : ℍ, e (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z) =
            projection Gamma z := by
  let := nativeMetric Gamma
  intro K hK E
  have hp := ActualPositive.actual_handle_loops_positive Gamma K hK E
  have hs := actual_handle_loops_exclude_disk_cusp Gamma K hK E
  let l : SL2Lift (Deck Gamma) := CoherentLift.classicalLift (Deck Gamma) Gamma.property.2
  let hd : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Gamma) l
  let hf : IsCancelSMul l.group ℍ := CoherentLift.classicalLift_free (Deck Gamma) Gamma.property.2
  let e := nativeLiftIsometry Gamma l
  let f := handleLoop K E loopA
  let g := handleLoop K E loopB
  let f' := SourceLoops.mapLoop e.symm f
  let g' := SourceLoops.mapLoop e.symm g
  have hfs : f'.Simple := (SourceLoops.mapLoop_simple_iff e.symm f).mpr hs.1
  have hgs : g'.Simple := (SourceLoops.mapLoop_simple_iff e.symm g).mpr hs.2.1
  have hfp : f'.PositiveHomotopyLength :=
    (SourceLoops.mapLoop_positiveHomotopyLength_iff e.symm f).mpr hp.1
  have hgp : g'.PositiveHomotopyLength :=
    (SourceLoops.mapLoop_positiveHomotopyLength_iff e.symm g).mpr hp.2
  obtain ⟨u, huf, hus, _, hul, humin⟩ :=
    WP.Geometry.HyperbolicModel.FreeLoops.exists_simple_primitive_geodesic_of_simple_positive
      l.group f' hfs hfp
  obtain ⟨v, hvg, hvs, _, hvl, hvmin⟩ :=
    WP.Geometry.HyperbolicModel.FreeLoops.exists_simple_primitive_geodesic_of_simple_positive
      l.group g' hgs hgp
  refine ⟨l, hd, hf, u, v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [f', f, SourceLoops.mapLoop_mapLoop_symm] using SourceLoops.mapLoop_freelyHomotopic e huf
  · simpa only [g', g, SourceLoops.mapLoop_mapLoop_symm] using SourceLoops.mapLoop_freelyHomotopic e hvg
  · exact (SourceLoops.mapLoop_simple_iff e _).mpr hus
  · exact (SourceLoops.mapLoop_simple_iff e _).mpr hvs
  · exact (SourceLoops.mapLoop_length e _).trans hul
  · exact (SourceLoops.mapLoop_length e _).trans hvl
  · exact mapLoop_length_minimum e _ u.period humin
  · exact mapLoop_length_minimum e _ v.period hvmin
  · exact nativeLift_projection Gamma l

end WP.V5.Local.ConformalWitness.GeodesicPair
