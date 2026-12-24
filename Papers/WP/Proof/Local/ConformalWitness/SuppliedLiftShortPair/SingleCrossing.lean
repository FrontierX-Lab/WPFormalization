import Papers.WP.Proof.Local.ConformalWitness.SuppliedLiftShortPair.Axes
import Papers.WP.Proof.Local.ConformalWitness.RoseCrossing.ActualCrossing
import Papers.WP.Proof.Local.ConformalWitness.RoseCurves.ShortPrimitiveAxes
import Papers.WP.Proof.Local.ConformalWitness.ActualCrossing.ActualPrimitiveCrossing

/-! The SAME original endpoint axes cross once and retain the ORIGINAL screen
period bound. No compact-surface classifier chooses a replacement basis. -/

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.SuppliedLiftShortPair

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.RoseCurves
open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.V5.Local.ConformalWitness.RoseCrossing
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

/-- Actual original short primitive representatives, once-crossing, ALL
free-class metric minima, literal simultaneous endpoints and periods<=n.
Only the ALREADY approved generic simple-curve/bigon result is consumed after
the actual original local CrossAt and every needed premise have been proved. -/
theorem original_short_primitive_singleCrossing (Gamma : SurfaceGroup)
    (l : SL2Lift (Deck Gamma)) (n : ℕ)
    (a : Fin 2 → PSL2) (ha : ∀ i, a i ∈ Gamma.val.group)
    (hS : ∀ i, rootScreen n (a i))
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1)) (hAlt : alternatingRays a) :
    letI := nativeMetric Gamma
    ∃ (hd : DiscreteTopology l.group)
      (hfree : IsCancelSMul l.group ℍ),
      letI := hd
      letI := hfree
      let e := nativeLiftIsometry Gamma l
      ∃ u : Fin 2 → PrimitiveAxis (DeckGroup l.group) univ,
        SingleCrossing (SourceLoops.mapLoop e (FreeLoops.primitiveLoop l.group (u 0)))
          (SourceLoops.mapLoop e (FreeLoops.primitiveLoop l.group (u 1))) ∧
        ∀ i,
          l.equivalence ((deckEquiv l.group).symm (u i).deck) = ⟨a i, ha i⟩ ∧
          (SourceLoops.mapLoop e (FreeLoops.primitiveLoop l.group (u i))).FreelyHomotopic
            (originalLoop Gamma (a i) (ha i)) ∧
          (SourceLoops.mapLoop e (FreeLoops.primitiveLoop l.group (u i))).Simple ∧
          (u i).period ≤ (n : ℝ) ∧
          (∀ b : Deck Gamma, ∀ m : ℕ, 2 ≤ m → b ^ m ≠ ⟨a i, ha i⟩) ∧
          (SourceLoops.mapLoop e (FreeLoops.primitiveLoop l.group (u i))).length =
            ENNReal.ofReal (u i).period ∧
          (∀ g : ClosedLoop (OrbitSurface Gamma),
            (SourceLoops.mapLoop e (FreeLoops.primitiveLoop l.group (u i))).UnorientedFreelyHomotopic g →
              ENNReal.ofReal (u i).period ≤ g.length) := by
  let := nativeMetric Gamma
  let hd : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Gamma) l
  let := hd
  let hn := CoherentLift.native_free_of_torsionFree (Deck Gamma) Gamma.property.2
  let hfree : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Gamma) l
  let := hfree
  obtain ⟨u, hu⟩ := original_short_axes Gamma l a ha hf hcross hAlt
  let e := nativeLiftIsometry Gamma l
  let f := originalLoop Gamma (a 0) (ha 0)
  let g := originalLoop Gamma (a 1) (ha 1)
  let f' := SourceLoops.mapLoop e.symm f
  let g' := SourceLoops.mapLoop e.symm g
  have hs := original_rose_loops_exclude_disk_cusp Gamma a ha hf hcross hAlt
  have hcrossS : SingleCrossing f' g' :=
    ActualCrossing.singleCrossing_mapLoop e.symm f g
      (original_rose_singleCrossing Gamma a ha hf hcross hAlt)
  have hfs : f'.Simple := (SourceLoops.mapLoop_simple_iff e.symm f).mpr (hs 0).1
  have hgs : g'.Simple := (SourceLoops.mapLoop_simple_iff e.symm g).mpr (hs 1).1
  have hus : (FreeLoops.primitiveLoop l.group (u 0)).Simple :=
    (SourceLoops.mapLoop_simple_iff e _).mp (hu 0).2.2.1
  have hvs : (FreeLoops.primitiveLoop l.group (u 1)).Simple :=
    (SourceLoops.mapLoop_simple_iff e _).mp (hu 1).2.2.1
  have huf : (FreeLoops.primitiveLoop l.group (u 0)).FreelyHomotopic f' :=
    ActualCrossing.mapLoop_freely_to_source e _ f (hu 0).2.1
  have hvg : (FreeLoops.primitiveLoop l.group (u 1)).FreelyHomotopic g' :=
    ActualCrossing.mapLoop_freely_to_source e _ g (hu 1).2.1
  have hraw := OrdinarySingleCrossing.single_crossing.1 l.group f' g' (u 0) (u 1)
    hfs hgs hcrossS hus hvs huf hvg
  refine ⟨hd, hfree, u, ActualCrossing.singleCrossing_mapLoop e _ _ hraw, ?_⟩
  intro i
  exact ⟨(hu i).1, (hu i).2.1, (hu i).2.2.1,
    (hu i).2.2.2.1.trans (rootScreen_displacement_le n (a i) (hS i)),
    (hu i).2.2.2.2⟩

end WP.V5.Local.ConformalWitness.SuppliedLiftShortPair
