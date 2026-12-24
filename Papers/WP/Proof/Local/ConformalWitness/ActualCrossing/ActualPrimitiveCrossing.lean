import Papers.WP.Proof.External.GenericAndStandardSingleCrossing
import Papers.WP.Proof.Local.ConformalWitness.ActualCrossing.HandleChart
import Papers.WP.Proof.Local.ConformalWitness.GeodesicPair.ActualPair

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ActualCrossing

open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.V5.Local.ConformalWitness.NonseparatingCurves WP.V5.Local.ConformalWitness.LoopSeparation
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.Topology.StandardOrientable

/-- Whole single crossing is transported by the original actual isometry,
with no orientation choice and no change to either trace or point carrier. -/
theorem singleCrossing_mapLoop {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (f g : ClosedLoop X) (h : SingleCrossing f g) :
    SingleCrossing (SourceLoops.mapLoop e f) (SourceLoops.mapLoop e g) := by
  obtain ⟨p, hint, hcross⟩ := h
  have hp := singleCrossing_image e e.toHomeomorph.isOpenEmbedding
    f.trace g.trace p hint hcross
  refine ⟨e p, ?_, ?_⟩
  · simpa only [SourceLoops.mapLoop_trace] using hp.1
  · simpa only [SourceLoops.mapLoop_trace] using hp.2

/-- The actual inverse transports the WHOLE oriented free homotopy. -/
theorem mapLoop_freely_to_source {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (f : ClosedLoop X) (g : ClosedLoop Y)
    (h : (SourceLoops.mapLoop e f).FreelyHomotopic g) :
    f.FreelyHomotopic (SourceLoops.mapLoop e.symm g) := by
  have hh := SourceLoops.mapLoop_freelyHomotopic e.symm h
  simpa only [SourceLoops.mapLoop_symm_mapLoop] using hh

/-- The static ordinary chart is genuinely transported through ORIGINAL K's
open ambient interior. Neither an actual K/E chart nor its crossing is prior. -/
theorem actual_handle_singleCrossing {X : Type} [TopologicalSpace X]
    (K : Set X) (E : PairModel K {p | p.val ∈ frontier K} 1 1) :
    SingleCrossing (handleLoop K E loopA) (handleLoop K E loopB) :=
  handle_singleCrossing_of_standard K E OrdinarySingleCrossing.single_crossing.2

/-- The SAME original compact handle supplies TWO actual simple primitive
geodesics with ONE genuine transverse intersection, using ONE original lift/
isometry pair. Full free classes, metric lengths/minima and pi-square remain. -/
theorem actual_handle_primitive_single_crossing (Gamma : SurfaceGroup) :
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
          SingleCrossing a b ∧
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
  obtain ⟨l, hd, hf, u, v, hau, hbv, has, hbs, hal, hbl, hamin, hbmin, hpi⟩ :=
    GeodesicPair.actual_handle_simple_geodesic_pair Gamma K hK E
  let := hd
  let := hf
  let e := nativeLiftIsometry Gamma l
  let f := handleLoop K E loopA
  let g := handleLoop K E loopB
  let f' := SourceLoops.mapLoop e.symm f
  let g' := SourceLoops.mapLoop e.symm g
  have hcross : SingleCrossing f' g' :=
    singleCrossing_mapLoop e.symm f g (actual_handle_singleCrossing K E)
  have hfs : f'.Simple := (SourceLoops.mapLoop_simple_iff e.symm f).mpr
    (actual_handle_loopA_simple K E)
  have hgs : g'.Simple := (SourceLoops.mapLoop_simple_iff e.symm g).mpr
    (actual_handle_loopB_simple K E)
  have hus : (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group u).Simple :=
    (SourceLoops.mapLoop_simple_iff e _).mp has
  have hvs : (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group v).Simple :=
    (SourceLoops.mapLoop_simple_iff e _).mp hbs
  have huf : (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group u).FreelyHomotopic f' := by
    exact mapLoop_freely_to_source e _ f hau
  have hvg : (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group v).FreelyHomotopic g' := by
    exact mapLoop_freely_to_source e _ g hbv
  have hraw := OrdinarySingleCrossing.single_crossing.1 l.group f' g' u v
    hfs hgs hcross hus hvs huf hvg
  exact ⟨l, hd, hf, u, v, singleCrossing_mapLoop e _ _ hraw,
    hau, hbv, has, hbs, hal, hbl, hamin, hbmin, hpi⟩

end WP.V5.Local.ConformalWitness.ActualCrossing
