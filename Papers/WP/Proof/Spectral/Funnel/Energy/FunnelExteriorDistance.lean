import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelExteriorCover
import Papers.WP.Proof.Geometry.ActualCutCollarSide.ActualSimpleCollarAxisAvoidance

/-! Physical outward radius is bounded by actual distance from the core.
In particular a compact quotient test occupies only a bounded radial band. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set Metric WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.ConvexDomain WP.V5.Stage1.FermiCollar
open scoped UpperHalfPlane MatrixGroups

/-- Every path from an exterior Fermi point to an actual core point must
traverse at least its physical radial distance, also in the quotient metric. -/
theorem exterior_fermi_radial_le_quotient_distance_to_core
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hconv : GeodesicallyConvex C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0)
    (z x : ℍ) (hz : 0 < (axialFermiChart (γ : SL(2, ℝ)) hγ z).1) (hx : x ∈ C) :
    (axialFermiChart (γ : SL(2, ℝ)) hγ z).1 ≤
      dist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ x) := by
  let A := conjugator γ hγ
  let i : BoundaryWall C := ⟨range (conjugateAxis A), A, rfl, hAxis⟩
  let E := axialFermiChart (γ : SL(2, ℝ)) hγ
  let P := A * quarterTurn
  have hPAxis : range (conjugateAxis P) = i.val :=
    WP.Geometry.HyperbolicCollar.range_conjugateAxis_quarterTurn A
  have hPpos : 0 < (P⁻¹ • o).re := by
    simpa only [P, mul_inv_rev, mul_smul] using quarterTurn_inv_positive (A⁻¹ • o) hSide
  have hPos : 0 < (A⁻¹ • z).re := by
    rw [axialFermiChart_formula] at hz
    change 0 < Real.arsinh ((A⁻¹ • z).re / (A⁻¹ • z).im) at hz
    simpa only [zero_mul] using (lt_div_iff₀ (A⁻¹ • z).im_pos).mp (Real.arsinh_pos_iff.mp hz)
  have hNeg (y : ℍ) (hy : y ∈ C) : (A⁻¹ • y).re ≤ 0 := by
    by_contra! hn
    have hReal : (P⁻¹ • y).re < 0 := by
      have h0 : quarterTurn⁻¹ 0 0 = 0 := by rw [quarterTurn_inv_val]; rfl
      have h1 : quarterTurn⁻¹ 1 1 = 0 := by rw [quarterTurn_inv_val]; rfl
      obtain ⟨he,hden⟩ := antidiagonal_re quarterTurn⁻¹ h0 h1 (A⁻¹ • y)
      rw [show P = A * quarterTurn from rfl, mul_inv_rev, mul_smul, he]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hn) hden
    have hWall := (same_axis_positive_negative_iff P (wallFrame C o ho i)
      (hPAxis.trans (wallFrame_spec C o ho i).1.symm) o hPpos
      (wallFrame_spec C o ho i).2 y).mp hReal
    exact hWall.not_ge (wall_inside_nonneg C hconv o ho i y hy)
  have hInf : infDist z (range (conjugateAxis A)) = (E z).1 := by
    change infDist z (range (hyperbolicAxis (γ : SL(2, ℝ)) hγ)) = (E z).1
    rw [actual_upstairs_distance_Fermi, abs_of_pos hz]
  rw [OrbitSurface.dist_projection]
  apply (le_infDist ⟨x, MulAction.mem_orbit_self x⟩).mpr
  intro y hy
  obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp hy
  have hCross := exists_axis_crossing_distance A z (g • x)
    (mul_nonpos_of_nonneg_of_nonpos hPos.le (hNeg (g • x) (hInv g x hx)))
  obtain ⟨p,hp,hDist⟩ := hCross
  change (E z).1 ≤ _
  rw [← hInf, ← hDist]
  exact (infDist_le_dist_of_mem hp).trans (le_add_of_nonneg_right dist_nonneg)

/-- A compact subset of the actual quotient occupies a uniformly bounded
outward radial region, even when the core itself has complete cusp ends. -/
theorem compact_outward_fermi_radial_bounded
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hconv : GeodesicallyConvex C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0)
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K) :
    ∃ T ≥ (0 : ℝ), ∀ z : ℍ, OrbitSurface.projection Γ z ∈ K →
      0 < (axialFermiChart (γ : SL(2, ℝ)) hγ z).1 →
      (axialFermiChart (γ : SL(2, ℝ)) hγ z).1 ≤ T := by
  by_cases h : K.Nonempty
  · let f (p : OrbitSurface Γ) := dist p (OrbitSurface.projection Γ o)
    have hf : Continuous f := continuous_id.dist continuous_const
    obtain ⟨p,hp,hMax⟩ := hK.exists_isMaxOn h hf.continuousOn
    refine ⟨f p,dist_nonneg,fun z hz hrad => ?_⟩
    exact (exterior_fermi_radial_le_quotient_distance_to_core Γ C hconv hInv o ho γ hγ
      hAxis hSide z o hrad (interior_subset ho)).trans (hMax hz)
  · exact ⟨0,le_rfl,fun z hz _ => (h ⟨OrbitSurface.projection Γ z,hz⟩).elim⟩

end WP.V5.Spectral.FunnelModes
