import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspRadialCap
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualMeridianGraphMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiRadialCap
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskNeighborhood
import Mathlib.Algebra.Field.Periodic

/-! Place the transverse seam of the literal original lifted Fermi
contour on its physical target parallel in the actual cut. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set Topology Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.FermiCollar
open WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

private theorem rendered_sole_meridian_closed_segment {J : Set Plane} (hJ : IsJordanCurve J)
    (hOrigin : (0 : Plane) ∈ inside J) {R ρ : ℝ} (hR : R < ρ)
    (hAvoid : Disjoint (closedBall (0 : Plane) (Real.exp R)) J)
    (m : ℝ → Plane) (hm : Continuous m) (hNorm : ∀ r, ‖m r‖ = Real.exp r)
    (hContact : m ρ ∈ J) (hUnique : ∀ r, m r ∈ J → r = ρ) :
    MapsTo m (Icc R ρ) (closedRegion J \ ball (0 : Plane) (Real.exp R)) := by
  have hSep := jordan_curve_theorem hJ
  have hDisk : closedBall (0 : Plane) (Real.exp R) ⊆ inside J := by
    have hCover : closedBall (0 : Plane) (Real.exp R) ⊆ inside J ∪ outside J := by
      rw [inside_union_outside]
      exact disjoint_left.mp hAvoid
    apply (((convex_closedBall (0 : Plane) (Real.exp R)).isPreconnected).subset_or_subset
      hSep.isOpen_inside hSep.isOpen_outside disjoint_inside_outside hCover).resolve_right
    intro ho
    exact disjoint_left.mp disjoint_inside_outside hOrigin (ho (mem_closedBall_self (Real.exp_pos R).le))
  have hStart : m R ∈ inside J := hDisk (by rw [mem_closedBall,dist_zero_right,hNorm])
  have hLower : m '' Iio ρ ⊆ inside J := by
    have hCover : m '' Iio ρ ⊆ inside J ∪ outside J := by
      rw [inside_union_outside]
      rintro _ ⟨r,hr,rfl⟩ hJr
      exact hr.ne (hUnique r hJr)
    apply (((convex_Iio ρ).isPreconnected).image m hm.continuousOn).subset_or_subset
      hSep.isOpen_inside hSep.isOpen_outside disjoint_inside_outside hCover |>.resolve_right
    intro ho
    exact disjoint_left.mp disjoint_inside_outside hStart (ho (mem_image_of_mem m hR))
  intro r hr
  refine ⟨?_,?_⟩
  · rcases hr.2.eq_or_lt with he | he
    · exact Or.inl (he.symm ▸ hContact)
    · exact Or.inr (hLower (mem_image_of_mem m he))
  · rw [mem_ball,dist_zero_right,hNorm,Real.exp_lt_exp]
    exact hr.1.not_gt

/-- The unique actual closed cyclic Fermi ray meets the outer
at one written contact. The entire physical radial segment from its
literal lifted foot to the round reference belongs to the closed shell. -/
theorem actual_original_cusp_closed_single_seam_segment
    (γ : SL(2, ℝ)) (P : SL(2, ℝ)) (L : ℝ) (hL : L ≠ 0)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L) (flip : Bool) (s R : ℝ)
    (q : ℝ → ℍ) (hDeck : ∀ t, q (t+1) = γ • q t) (t₀ : ℝ) (n : ℤ) :
    let K := Subgroup.zpowers γ
    let πK := OrbitSurface.projection K
    let e := original_cusp_jordan_rendering γ P L hL hForm flip
    let fR (t : ℝ) := (e (πK (q t))).val
    let B := (fun x : OrbitSurface K => (e x).val) ⁻¹' (closedRegion (range fR) \ ball 0 (Real.exp R))
    let ray (r : ℝ) := πK (originalCuspChartPoint P flip r s)
    let S := Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray
    let θ (t : ℝ) := (originalCuspSecantChart P flip (q t)).re
    let ρ := (originalCuspSecantChart P flip (q t₀)).im
    let W (r : ℝ) := originalCuspChartPoint P flip r (θ t₀)
    IsJordanCurve (range fR) → (0 : Plane) ∈ inside (range fR) → (∀ t, Real.exp R < ‖fR t‖) →
    S = {t₀} → θ t₀ = s+(n : ℝ)*L →
    R < ρ ∧ q t₀ = W ρ ∧ (∀ r, πK (W r) = ray r) ∧ MapsTo (πK ∘ W) (Icc R ρ) B := by
  let K := Subgroup.zpowers γ
  let πK := OrbitSurface.projection K
  let e := original_cusp_jordan_rendering γ P L hL hForm flip
  let c (x : OrbitSurface K) := (e x).val
  let fR (t : ℝ) := c (πK (q t))
  let B := c ⁻¹' (closedRegion (range fR) \ ball 0 (Real.exp R))
  let d := originalCuspSecantChart P flip
  let θ (t : ℝ) := (d (q t)).re
  let ρ := (d (q t₀)).im
  let W (r : ℝ) := originalCuspChartPoint P flip r (θ t₀)
  let W₀ (r : ℝ) := originalCuspChartPoint P flip r s
  let ray (r : ℝ) := πK (W₀ r)
  let m (r : ℝ) := c (ray r)
  change IsJordanCurve (range fR) → _
  intro hJ hOrigin hOuter hOnly hAngle
  have hPoint : q t₀ = W ρ := by
    apply d.injective
    rw [originalCuspSecantChart_chartPoint]
  let a : K := ⟨(γ : SL(2, ℝ))^n,Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩⟩
  let b : K := ⟨γ,Subgroup.mem_zpowers _⟩
  have hSameRay (r : ℝ) : πK (W r) = ray r := by
    have he : W r = ((γ : SL(2, ℝ))^n) • W₀ r := by
      apply d.injective
      change d (originalCuspChartPoint P flip r (θ t₀)) = _
      rw [originalCuspSecantChart_chartPoint]
      have hd := cuspCoordinates_zpow P γ L hForm n (W₀ r)
      have hRe := congrArg Prod.fst hd
      have hIm := congrArg Prod.snd hd
      have hPoint := originalCuspSecantChart_chartPoint P flip r s
      apply Complex.ext
      · change θ t₀ = (d (γ ^ n • W₀ r)).re
        change (P⁻¹ • (γ ^ n • W₀ r)).re = (P⁻¹ • W₀ r).re + (n : ℝ) * L at hRe
        have hStart := congrArg Complex.re hPoint
        change (d (W₀ r)).re = s at hStart
        rw [originalCuspSecantChart_re, hRe, ← originalCuspSecantChart_re P flip (W₀ r), hStart]
        exact hAngle
      · change r = (d (γ ^ n • W₀ r)).im
        have hHeight :
            Real.log (P⁻¹ • (γ ^ n • W₀ r)).im = Real.log (P⁻¹ • W₀ r).im := hIm
        have hStart := congrArg Complex.im hPoint
        change (d (W₀ r)).im = r at hStart
        change r = (originalCuspSecantChart P flip (γ ^ n • W₀ r)).im
        rw [originalCuspSecantChart_im, hHeight, ← originalCuspSecantChart_im, hStart]
    exact (congrArg πK he).trans (OrbitSurface.projection_smul K a (W₀ r))
  have hNorm : ∀ r, ‖m r‖ = Real.exp r := (original_cusp_rendered_meridian_segment γ P L hL hForm flip s).1
  have hmCont : Continuous m := continuous_subtype_val.comp (e.continuous.comp
    (actual_cusp_chart_meridian_isClosedEmbedding γ P L hForm flip s).continuous)
  have hInjC : Injective c := Subtype.val_injective.comp e.injective
  have hRayInj : Injective ray := (actual_cusp_chart_meridian_isClosedEmbedding γ P L hForm flip s).injective
  have hFoot : πK (q t₀) = ray ρ := (congrArg πK hPoint).trans (hSameRay ρ)
  have hmFoot : m ρ = fR t₀ := (congrArg c hFoot).symm
  have hRρ : R < ρ := by
    apply Real.exp_lt_exp.mp
    rw [←hNorm ρ,hmFoot]
    exact hOuter t₀
  have hPer : Periodic (πK ∘ q) 1 := by
    intro t
    change πK (q (t+1)) = πK (q t)
    rw [hDeck]
    exact OrbitSurface.projection_smul K b (q t)
  have hUnique (r : ℝ) (hr : m r ∈ range fR) : r = ρ := by
    obtain ⟨t,ht⟩ := hr
    obtain ⟨u,hu,hEq⟩ := hPer.exists_mem_Ico₀ zero_lt_one t
    have hU : πK (q u) = ray r := hEq.symm.trans (hInjC ht)
    have hEvent : u ∈ Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray := ⟨hu,⟨r,hU.symm⟩⟩
    have hu' : u = t₀ := mem_singleton_iff.mp (hOnly ▸ hEvent)
    have hU' : πK (q t₀) = ray r := hu' ▸ hU
    exact hRayInj (hU'.symm.trans hFoot)
  have hAvoid : Disjoint (closedBall (0 : Plane) (Real.exp R)) (range fR) := by
    apply disjoint_left.mpr
    rintro _ h ⟨t,rfl⟩
    exact (hOuter t).not_ge (by simpa only [mem_closedBall,dist_zero_right] using h)
  have hSegment : MapsTo m (Icc R ρ) (closedRegion (range fR) \ ball (0 : Plane) (Real.exp R)) :=
    rendered_sole_meridian_closed_segment hJ hOrigin hRρ hAvoid m hmCont hNorm ⟨t₀,hmFoot.symm⟩ hUnique
  refine ⟨hRρ,hPoint,hSameRay,?_⟩
  intro r hr
  change c (πK (W r)) ∈ closedRegion (range fR) \ ball (0 : Plane) (Real.exp R)
  rw [hSameRay]
  exact hSegment hr

end WP.Spectral.RelativeGeodesic
