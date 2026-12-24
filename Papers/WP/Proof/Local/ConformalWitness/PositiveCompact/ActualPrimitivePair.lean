import Papers.WP.Proof.Local.ConformalWitness.PositiveCompact.CanonicalPositiveLoops
import Papers.WP.Proof.Local.ConformalWitness.GeodesicPair.ActualPair

/-! ONE actual lift and two actual primitive representatives of the GIVEN
positive-genus physical compact pair's literal first handle curves. -/

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.PositiveCompact

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.V5.Local.ConformalWitness.NonseparatingCurves
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableEuler
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

/-- The two EXACT first canonical curves of the GIVEN actual K/E, not newly
chosen genus or topological generators, have simultaneous primitive geodesic
representatives. All whole free classes, original point maps, metric length
and minima are retained; crossing/static-model dictionary remains separate. -/
theorem actual_positive_compact_primitive_pair (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (K : Set (OrbitSurface Gamma)) (p b : ℕ) (hp : 0 < p)
      (E : PairModel K {x | x.val ∈ frontier K} p b),
      let f := genusLoop K p b (Or.inl hp) E
        (loopOfArc p b (Or.inl hp) (.a ⟨0, hp⟩) rfl)
      let g := genusLoop K p b (Or.inl hp) E
        (loopOfArc p b (Or.inl hp) (.b ⟨0, hp⟩) rfl)
      ∃ (l : SL2Lift (Deck Gamma)) (hd : DiscreteTopology l.group)
        (hfree : IsCancelSMul l.group ℍ),
        letI := hd
        letI := hfree
        let e := nativeLiftIsometry Gamma l
        ∃ u v : PrimitiveAxis (DeckGroup l.group) univ,
          let a := SourceLoops.mapLoop e (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group u)
          let c := SourceLoops.mapLoop e (WP.Geometry.HyperbolicModel.FreeLoops.primitiveLoop l.group v)
          a.FreelyHomotopic f ∧ c.FreelyHomotopic g ∧ a.Simple ∧ c.Simple ∧
          a.length = ENNReal.ofReal u.period ∧ c.length = ENNReal.ofReal v.period ∧
          (∀ h : ClosedLoop (OrbitSurface Gamma), a.UnorientedFreelyHomotopic h →
            ENNReal.ofReal u.period ≤ h.length) ∧
          (∀ h : ClosedLoop (OrbitSurface Gamma), c.UnorientedFreelyHomotopic h →
            ENNReal.ofReal v.period ≤ h.length) ∧
          ∀ z : ℍ, e (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z) =
            projection Gamma z := by
  let := nativeMetric Gamma
  intro K p b hp E
  have h := actual_first_handle_positive Gamma K p b hp E
  let l : SL2Lift (Deck Gamma) := CoherentLift.classicalLift (Deck Gamma) Gamma.property.2
  let hd : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Gamma) l
  let hfree : IsCancelSMul l.group ℍ := CoherentLift.classicalLift_free (Deck Gamma) Gamma.property.2
  let e := nativeLiftIsometry Gamma l
  let f := genusLoop K p b (Or.inl hp) E (loopOfArc p b (Or.inl hp) (.a ⟨0, hp⟩) rfl)
  let g := genusLoop K p b (Or.inl hp) E (loopOfArc p b (Or.inl hp) (.b ⟨0, hp⟩) rfl)
  let f' := SourceLoops.mapLoop e.symm f
  let g' := SourceLoops.mapLoop e.symm g
  have hfs : f'.Simple := (SourceLoops.mapLoop_simple_iff e.symm f).mpr h.1
  have hgs : g'.Simple := (SourceLoops.mapLoop_simple_iff e.symm g).mpr h.2.1
  have hfp : f'.PositiveHomotopyLength :=
    (SourceLoops.mapLoop_positiveHomotopyLength_iff e.symm f).mpr h.2.2.2.2.1
  have hgp : g'.PositiveHomotopyLength :=
    (SourceLoops.mapLoop_positiveHomotopyLength_iff e.symm g).mpr h.2.2.2.2.2
  obtain ⟨u, huf, hus, _, hul, humin⟩ :=
    WP.Geometry.HyperbolicModel.FreeLoops.exists_simple_primitive_geodesic_of_simple_positive
      l.group f' hfs hfp
  obtain ⟨v, hvg, hvs, _, hvl, hvmin⟩ :=
    WP.Geometry.HyperbolicModel.FreeLoops.exists_simple_primitive_geodesic_of_simple_positive
      l.group g' hgs hgp
  refine ⟨l, hd, hfree, u, v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nativeLift_projection Gamma l⟩
  · simpa only [f', SourceLoops.mapLoop_mapLoop_symm] using SourceLoops.mapLoop_freelyHomotopic e huf
  · simpa only [g', SourceLoops.mapLoop_mapLoop_symm] using SourceLoops.mapLoop_freelyHomotopic e hvg
  · exact (SourceLoops.mapLoop_simple_iff e _).mpr hus
  · exact (SourceLoops.mapLoop_simple_iff e _).mpr hvs
  · exact (SourceLoops.mapLoop_length e _).trans hul
  · exact (SourceLoops.mapLoop_length e _).trans hvl
  · exact WP.V5.Local.ConformalWitness.GeodesicPair.mapLoop_length_minimum e _ u.period humin
  · exact WP.V5.Local.ConformalWitness.GeodesicPair.mapLoop_length_minimum e _ v.period hvmin

end WP.V5.Local.ConformalWitness.PositiveCompact
