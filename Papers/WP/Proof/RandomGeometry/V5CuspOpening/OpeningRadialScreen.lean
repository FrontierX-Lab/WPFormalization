import Papers.WP.Proof.Local.FilledNetPresmoothing
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginActualRootDelaunay
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningOldScreen
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningDegreeOneDevelopment

/-! The radial net cutoff on the original labelled sample is transported
to the old tile of the same strict tree, with the physical rib height. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose

open WP.V5.DenseGeometry
open Set MeasureTheory Filter
open scoped ENNReal _root_.Topology UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening

open WP.V5.Brownian.BC.FiniteForestGeometry
open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.External WP.External.HyperbolicPacking
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.OpeningHead
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.ModifiedArea WP.V5.Spectral.CuspRelative
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

set_option maxHeartbeats 2700000 in
-- Both the fixed labelled source and the actual normalized tree are kept in the statement.
/-- The net estimate at the distinguished original cusp, evaluated
at the physical scale of the strict old tree. -/
theorem joint_opening_old_radial_screen :
    let F := actualFiniteWPNormalizedGeometrySource
    let D := fun N (hs : WP.Stable 0 (N + 2)) =>
      actualFiniteWPDictionary ((W₀).typeData 0 (N + 2) hs)
    ∃ (M : NNReal) (u₀ C : ℝ), 1 < u₀ ∧ 0 < C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (hs : WP.Stable 0 (N+2)),
      let u := Real.sqrt ((N:ℝ)+2)
      u₀ ≤ u →
      ∃ bad : Set ((G₀).Moduli 0 (N+2) (fun _ => 0)), MeasurableSet bad ∧
        wpProbability G₀ 0 (N+2) bad ≤ ENNReal.ofReal (C*resistanceFailureRate u) ∧
        ∀ᵐ X ∂wpProbability G₀ 0 (N+2), X ∉ bad →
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
              ∀ (hy : 0 < y) (x : ℝ),
                φ (OrbitSurface.projection Δ (openingRailPoint x y hy)) = 1 := by
  intro F D
  obtain ⟨M,u₀,C,hu₀,hC,hN1,_⟩ := joint_net_original_radial_cutoff
  refine ⟨M,u₀,C,hu₀,hC,?_⟩
  intro N hN hs u hu
  obtain ⟨bad,hBadMeas,hBad,hCut⟩ := hN1 N (by omega) hs 0 u hu
  refine ⟨bad,hBadMeas,hBad,?_⟩
  filter_upwards [old_wp_opening_cutoff_transport_ae (D N hs),
    original_wp_true_voronoi_rib_height_ae actual_old_opening_root_delaunay hN (D N hs)]
      with X hTransfer hRibs
  intro hX
  obtain ⟨ht,_,hPeriod,hTransfer⟩ := hTransfer
  obtain ⟨ht',v,hv,hHeight⟩ := hRibs
  have hEq : ht' = ht := Subsingleton.elim _ _
  subst ht'
  let U := ((W₀).typeData 0 (N + 2) hs).sourceCusps X
  let _ := U.discrete
  let _ := U.free
  obtain ⟨f,hLip,hRange,hOne,hArea,_,gx,gy,hGrad,hEnergy⟩ := hCut X hX
  obtain ⟨φ,hφ,hφRange,_,hφEnergy,hφArea,hφHigh⟩ :=
    hTransfer f M hLip (hOne.mono subset_closure)
  refine ⟨ht,v,φ,hv,hHeight,hφ,?_,hφArea.le.trans hArea,
    hφEnergy.le.trans ((weakEnergy_eq_gradientEnergy _ hGrad).trans_le hEnergy),hPeriod,?_⟩
  · intro q
    have hq : φ q ∈ range f := hφRange ▸ mem_range_self _
    obtain ⟨p,hp⟩ := hq
    exact hp ▸ hRange p
  · simpa only [one_div] using hφHigh

end WP.V5.CuspOpening
