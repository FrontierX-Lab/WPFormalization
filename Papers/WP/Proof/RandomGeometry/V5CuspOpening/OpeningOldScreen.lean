import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalN1Cutoff
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningOldDelaunayRoot

/-! On the original old WP fibre of P.3, the exceptional set from N.2
and the physical lower-rib test of O.1 give the very same normalized
old cutoff and the very same developed root tile. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000

open Set MeasureTheory Filter
open scoped ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening

open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.External WP.External.HyperbolicPacking
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.OpeningHead
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.ModifiedArea WP.V5.Spectral.CuspRelative
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

universe u v w z

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W)

include T MI Slices in
/-- The old input to P.3 with the original size choice
`u = sqrt (N+2)`. Outside the one Borel exceptional set from N.2 and
the rib height test, the actual finite realization supplies the
normalized original cutoff, its energy and area budgets, and a
physical root corner with both old ribs below the selected height. -/
theorem wp_original_old_opening_screen_at_sqrt_size
    (F : ClassicalFiniteGeometrySource)
    (D : ∀ (N : ℕ) (hs : WP.Stable 0 (N+2)),
      ClassicalFiniteWPDictionary SB N hs (W.typeData 0 (N+2) hs) F)
    (hChoquet : ∀ (N : ℕ) (Q : Set FiniteTree), AnalyticSet Q →
      NullMeasurableSet Q (fixedSizeTreeMeasure 0 N))
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation) (hArea : BiLipschitzFaceAreaComparison)
    (hHeat : ClassicalHyperbolicHeatTimeOne)
    (hBishop : ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      letI := g.charts
      letI : MetricSpace X := X.metric
      IsConnected (univ : Set X) →
      ∀ K : ℝ, 0 < K → (∀ x : X, -K ≤ gaussianCurvature g.weight x) →
      ∀ (R : ℝ), 0 < R → ∀ x : X,
        X.measure (Metric.ball x R) ≤ ENNReal.ofReal (2*Real.pi/K*(Real.cosh (Real.sqrt K*R)-1)))
    (hCap : ClosedPlanarBoundaryCapping) (hResistance : PlanarResistanceCountComparison)
    (hBC : ClassicalBCOldRootDelaunay) :
    ∃ (M : NNReal) (u₀ C : ℝ), 1 < u₀ ∧ 0 < C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (hs : WP.Stable 0 (N+2)),
      let u := Real.sqrt ((N:ℝ)+2)
      u₀ ≤ u →
      ∃ bad : Set (G.Moduli 0 (N+2) (fun _ => 0)), MeasurableSet bad ∧
        wpProbability G 0 (N+2) bad ≤ ENNReal.ofReal (C*resistanceFailureRate u) ∧
        ∀ᵐ X ∂wpProbability G 0 (N+2), X ∉ bad →
          ∃ ht : Common.StrictAdmissible 0 ((D N hs).encode X).1.1 ((D N hs).encode X).1.2,
          let t : Common.StrictFiniteTree 0 := ⟨((D N hs).encode X).1,ht⟩
          let R := F.realize t
          let Δ := R.cusps.lift.group
          letI := R.cusps.discrete
          letI := R.cusps.free
          ∃ (v : ℍ) (φ : OrbitSurface Δ → ℝ),
            v ∈ oldOpeningRootVoronoiCorner t R ∧
            IsGreatest (UpperHalfPlane.im '' (oldOpeningLeftRibAt v ∪ oldOpeningRightRibAt v))
              (originalWPNormalizedTileHeight (D N hs) X) ∧
            LipschitzWith M φ ∧ (∀ q, φ q ∈ Icc (0:ℝ) 1) ∧
            OrbitSurface.area Δ (Function.support φ) ≤ ENNReal.ofReal (C*u) ∧
            weakEnergy Δ (fun q => (φ q:ℂ)) ≤ ENNReal.ofReal (C / Real.log u) ∧
            (∀ z : ℍ, OrbitSurface.projection Δ (openingMatrix 0 • z) =
              OrbitSurface.projection Δ z) ∧
            ∀ (H₀ : ℝ), 0 ≤ H₀ → ∀ y ≥ H₀+2+capCircumference⁻¹,
              ∀ (hy : 0 < y) (x : ℝ), φ (OrbitSurface.projection Δ (openingRailPoint x y hy)) = 1 := by
  obtain ⟨M,u₀,C,hu₀,hC,hN1,_⟩ :=
    wp_original_n1_distinguished_cutoff W T MI Slices F D hChoquet hMin hHess hBow
      hArea hHeat hBishop hCap hResistance
  refine ⟨M,u₀,C,hu₀,hC,?_⟩
  intro N hN hs u hu
  obtain ⟨bad,hBadMeas,hBad,hCut⟩ := hN1 N (by omega) hs u hu
  refine ⟨bad,hBadMeas,hBad,?_⟩
  filter_upwards [old_wp_opening_cutoff_transport_ae (D N hs),
    original_wp_true_voronoi_rib_height_ae hBC hN (D N hs)] with X hTransfer hRibs
  intro hX
  obtain ⟨ht,_,hPeriod,hTransfer⟩ := hTransfer
  obtain ⟨ht',v,hv,hHeight⟩ := hRibs
  have hEq : ht' = ht := Subsingleton.elim _ _
  subst ht'
  obtain ⟨f,hLip,hRange,hOne,hArea,hEnergy⟩ := hCut X hX
  obtain ⟨φ,hφ,hφRange,_,hφEnergy,hφArea,hφHigh⟩ :=
    hTransfer f M hLip (hOne.mono subset_closure)
  refine ⟨ht,v,φ,hv,hHeight,hφ,?_,hφArea.le.trans hArea,hφEnergy.le.trans hEnergy,hPeriod,?_⟩
  · intro q
    have hq : φ q ∈ range f := hφRange ▸ mem_range_self _
    obtain ⟨p,hp⟩ := hq
    exact hp ▸ hRange p
  · simpa only [one_div] using hφHigh

end WP.V5.CuspOpening
