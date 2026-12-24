import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.RootedParameters

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.RootedGeodesics

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Stage1
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.V5.Local.ConformalWitness.NonseparatingCurves WP.V5.Local.ConformalWitness.LoopSeparation
open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking
open WP.Topology.StandardOrientable

/-- ONE actual compact handle supplies ONE actual lift and two genuine
primitive geodesics. Their ACTUAL crossing selects one pair of covering
phases and one deck element, and one literal frame moves it to I. The SAME
axes give complete actual self/cross fibers and actual subgroup translates.
All original whole free classes, metric lengths and covering graphs remain. -/
theorem actual_handle_rooted_geodesic_pair (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (K : Set (OrbitSurface Gamma)) (_hK : IsCompact K)
      (E : PairModel K {p | p.val ∈ frontier K} 1 1),
      ∃ (l : SL2Lift (Deck Gamma)) (hd : DiscreteTopology l.group)
        (hf : IsCancelSMul l.group ℍ),
        letI := hd
        letI := hf
        ∃ u v : PrimitiveAxis (DeckGroup l.group) univ,
          let e := nativeLiftIsometry Gamma l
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
          (∀ z : ℍ, e (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z) =
            projection Gamma z) ∧
          ∃ (s t : ℝ) (delta : l.group),
            let h := modelFrame (u.axis s, 0)
            let c := framedAxis Gamma l h 1 u s
            let d := framedAxis Gamma l h delta⁻¹ v t
            c 0 = UpperHalfPlane.I ∧ d 0 = UpperHalfPlane.I ∧
            Isometry c ∧ Isometry d ∧
            framedDeck Gamma l h 1 u ∈ (reframedSurface Gamma h).val.group ∧
            framedDeck Gamma l h delta⁻¹ v ∈ (reframedSurface Gamma h).val.group ∧
            (∀ r : ℝ, framedDeck Gamma l h 1 u • c r = c (r + u.period)) ∧
            (∀ r : ℝ, framedDeck Gamma l h delta⁻¹ v • d r = d (r + v.period)) ∧
            (∀ x y : ℝ, x ∈ Icc 0 u.period → y ∈ Icc 0 u.period →
              projection (reframedSurface Gamma h) (c x) = projection (reframedSurface Gamma h) (c y) →
              x = y ∨ (x = 0 ∧ y = u.period) ∨ (x = u.period ∧ y = 0)) ∧
            (∀ x y : ℝ, x ∈ Icc 0 v.period → y ∈ Icc 0 v.period →
              projection (reframedSurface Gamma h) (d x) = projection (reframedSurface Gamma h) (d y) →
              x = y ∨ (x = 0 ∧ y = v.period) ∨ (x = v.period ∧ y = 0)) ∧
            (∀ x y : ℝ, x ∈ Icc 0 u.period → y ∈ Icc 0 v.period →
              projection (reframedSurface Gamma h) (c x) = projection (reframedSurface Gamma h) (d y) →
              (x = 0 ∨ x = u.period) ∧ (y = 0 ∨ y = v.period)) := by
  let := nativeMetric Gamma
  intro K hK E
  obtain ⟨l, hd, hf, u, v, hcross, hau, hbv, has, hbs, hal, hbl, hamin, hbmin, hpi⟩ :=
    ActualCrossing.actual_handle_primitive_single_crossing Gamma K hK E
  let := hd
  let := hf
  let e := nativeLiftIsometry Gamma l
  have hus : (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group u).Simple :=
    (SourceLoops.mapLoop_simple_iff e _).mp has
  have hvs : (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group v).Simple :=
    (SourceLoops.mapLoop_simple_iff e _).mp hbs
  have hraw : SingleCrossing (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group u)
      (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group v) := by
    have hh := ActualCrossing.singleCrossing_mapLoop e.symm _ _ hcross
    simpa only [e, SourceLoops.mapLoop_symm_mapLoop] using hh
  exact ⟨l, hd, hf, u, v, hcross, hau, hbv, has, hbs, hal, hbl, hamin, hbmin, hpi,
    exists_rooted_geodesic_parameters Gamma l u v hus hvs hraw⟩

end WP.V5.Local.ConformalWitness.RootedGeodesics
