import Papers.WP.Proof.Local.ConformalWitness.PositivePieceDetection.FirstHandleCrossing
import Papers.WP.Proof.Local.ConformalWitness.EmbeddedHalfBoundary.PhysicalBoundary
import Papers.WP.Proof.Local.ConformalWitness.ChordScreen.ActualAlternatingPair
import Papers.WP.Proof.Local.ConformalWitness.HandleDetection.BorelNullTransfer

noncomputable section
open Set Topology MeasureTheory Filter ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.PositivePieceDetection

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1 WP.V5.Local.WindowGroup
open WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.RootedGeodesics
open WP.V5.Local.ConformalWitness.ChordScreen WP.V5.Local.ConformalWitness.HandleDetection
open WP.V5.Local.ConformalWitness.OneBoundaryAtlas
open WP.Topology.StandardOrientable WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

/-- The ORIGINAL positive-p compact pair, at arbitrary boundary count,
produces a real finite FULL-window witness after a genuine frame change. -/
theorem actual_positive_pair_alternating (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (K : Set (OrbitSurface Gamma)) (p b : ℕ) (_hp : 0 < p)
      (_E : PairModel K {x | x.val ∈ frontier K} p b),
      ∃ (h : PSL2) (n : ℕ), alternatingPair (reframedSurface Gamma h) n := by
  let := nativeMetric Gamma
  intro K p b hp E
  obtain ⟨l, hd, hfree, u, v, hus, hvs, hc⟩ :=
    actual_positive_pair_primitive_crossing Gamma K p b hp E
  let := hd
  let := hfree
  obtain ⟨s, t, delta, hc0, hd0, hci, hdi, hmem0, hmem1, htrans0, htrans1,
    hu, hv, hcross⟩ := exists_rooted_geodesic_parameters Gamma l u v hus hvs hc
  let h := modelFrame (u.axis s, 0)
  obtain ⟨n, hn⟩ := axes_alternatingPair (reframedSurface Gamma h)
    (framedDeck Gamma l h 1 u) (framedDeck Gamma l h delta⁻¹ v)
    (framedAxis Gamma l h 1 u s) (framedAxis Gamma l h delta⁻¹ v t)
    hmem0 hmem1 hci hdi u.period v.period u.period_pos v.period_pos
    hc0 hd0 htrans0 htrans1 hu hv hcross
  exact ⟨h, n, hn⟩

/-- The broad geometric occurrence with arbitrary original B,p>0,b is
EXACTLY the original physical(1,1) occurrence. No genus is defined from a
probability event, and no short-screen/statistical premise is added. -/
theorem compactPositivePiece_iff_embeddedOneHandle (Gamma : SurfaceGroup) :
    Handles.compactPositivePiece (OrbitSurface Gamma) ↔
      embeddedOneHandle (OrbitSurface Gamma) := by
  constructor
  · rintro ⟨K, _hK, B, p, b, hp, ⟨E⟩⟩
    let := nativeMetric Gamma
    let := actualAmbientChartedSpace Gamma
    have hB := EmbeddedHalfBoundary.pairModel_boundary_eq_physical_frontier_complex K B p b E
    have E' : PairModel K (Subtype.val ⁻¹' frontier K) p b := by
      rw [← hB]
      exact E
    obtain ⟨h, n, hn⟩ := actual_positive_pair_alternating Gamma K p b hp E'
    let := nativeMetric (reframedSurface Gamma h)
    exact embeddedOneHandle_of_isometry (nativeReframe Gamma h).symm
      (embeddedOneHandle_of_alternatingPair (reframedSurface Gamma h) n hn)
  · exact embeddedOneHandle_compactPositivePiece

/-- A TRUE Borel event on the original SurfaceGroup counting sigma, derived
from actual geometric witnesses rather than assumed for arbitrary embeddings. -/
theorem measurableSet_compactPositivePiece :
    MeasurableSet {Gamma : SurfaceGroup | Handles.compactPositivePiece (OrbitSurface Gamma)} := by
  have he : {Gamma : SurfaceGroup | Handles.compactPositivePiece (OrbitSurface Gamma)} =
      {Gamma : SurfaceGroup | embeddedOneHandle (OrbitSurface Gamma)} := by
    ext Gamma
    exact compactPositivePiece_iff_embeddedOneHandle Gamma
  rw [he]
  exact measurableSet_embeddedOneHandle

/-- Full-window TV, countable screen-null transfer and actual reframe
invariance now exclude EVERY compact positive standard-pair occurrence.
The genuine prelimit rare-screen estimate remains the explicit hzero. -/
theorem compactPositivePiece_null_of_window_tv
    (mu : Measure SurfaceGroup) (nu : ℕ → Measure SurfaceGroup)
    [IsFiniteMeasure mu] [∀ k, IsFiniteMeasure (nu k)]
    (hInv : ∀ h : PSL2, mu.map (fun Gamma => reframedSurface Gamma h) = mu)
    (hTV : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((nu k).map (fun Gamma => actualFullWindow Gamma N))
      (mu.map (fun Gamma => actualFullWindow Gamma N))) atTop (𝓝 0))
    (hzero : ∀ n : ℕ, Tendsto (fun k =>
      ((nu k) {Gamma | alternatingPair Gamma n}).toReal) atTop (𝓝 0)) :
    mu {Gamma | Handles.compactPositivePiece (OrbitSurface Gamma)} = 0 := by
  have he : {Gamma : SurfaceGroup | Handles.compactPositivePiece (OrbitSurface Gamma)} =
      {Gamma : SurfaceGroup | embeddedOneHandle (OrbitSurface Gamma)} := by
    ext Gamma
    exact compactPositivePiece_iff_embeddedOneHandle Gamma
  rw [he]
  exact embeddedOneHandle_null_of_window_tv mu nu hInv hTV hzero

end WP.V5.Local.ConformalWitness.PositivePieceDetection
