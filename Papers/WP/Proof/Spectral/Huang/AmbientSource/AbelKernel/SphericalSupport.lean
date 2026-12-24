import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SphericalAverage
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete


noncomputable section
set_option autoImplicit false

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.NativeQuotient
open WP.V5.Local.ConformalWitness WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.AmbientSpectral

private theorem axis_zero_eq_model : axis 0 = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext_re_im <;> simp [axis]

/-- In the original quotient metric, a point on a spherical trajectory
is at most the elapsed absolute time from its starting point. -/
theorem dist_actual_sphericalPoint_le (Γ : SurfaceGroup) (z : ℍ) (θ t : ℝ) :
    letI := metricSpaceFromSpecification Γ (quotientGeometrySpecification Γ)
    dist (projection Γ z) (projection Γ (modelFrame (z, θ) • axis t)) ≤ |t| := by
  letI := metricSpaceFromSpecification Γ (quotientGeometrySpecification Γ)
  let g := modelFrame (z, θ)
  have hRoot : g • axis 0 = z := by rw [axis_zero_eq_model]; exact modelFrame_smul_I _
  rw [installed_dist_eq Γ (quotientGeometrySpecification Γ), quotientDistance_projection]
  calc
    orbitDistance Γ z (g • axis t) ≤ dist z (g • axis t) :=
      infDist_le_dist_of_mem (MulAction.mem_orbit_self (g • axis t))
    _ = |t| := by
      rw [← hRoot, (native_geodesicFlow_lift_isometry g).dist_eq 0 t, Real.dist_eq,
        zero_sub, abs_neg]

/-- The same compact ball controls time on any bounded interval. This is a
bound for the support in the original topology and metric. -/
theorem rawAngularMean_tsupport_subset_closedBall (Γ : SurfaceGroup)
    (u : OrbitSurface Γ → ℂ) (t T R : ℝ) (hTime : |t| ≤ T) (o : OrbitSurface Γ) :
    letI := metricSpaceFromSpecification Γ (quotientGeometrySpecification Γ)
    tsupport u ⊆ closedBall o R → tsupport (rawAngularMean Γ u t) ⊆ closedBall o (R + T) := by
  letI := metricSpaceFromSpecification Γ (quotientGeometrySpecification Γ)
  intro hSupp
  have hClosed : IsClosed (closedBall o (R + T)) := by
    have h := isClosed_closedBall (x := o) (ε := R + T)
    rw [WP.V5.Local.Statements.quotient_native_topology Γ (quotientGeometrySpecification Γ)] at h
    exact h
  apply closure_minimal _ hClosed
  intro p hp
  by_contra hOutside
  obtain ⟨z, rfl⟩ := projection_surjective Γ p
  have hZero (θ : ℝ) : u (projection Γ (modelFrame (z, θ) • axis t)) = 0 := by
    let q := projection Γ (modelFrame (z, θ) • axis t)
    by_contra hNonzero
    have hQ : q ∈ tsupport u := subset_closure (show q ∈ Function.support u from hNonzero)
    have hBound : dist q o ≤ R := mem_closedBall.mp (hSupp hQ)
    have hPair : dist (projection Γ z) q ≤ T :=
      (dist_actual_sphericalPoint_le Γ z θ t).trans hTime
    exact hOutside (mem_closedBall.mpr ((dist_triangle _ q _).trans (by linarith)))
  have hMean : rawAngularMean Γ u t (projection Γ z) = 0 := by
    simp only [rawAngularMean_projection, hZero, integral_zero]
  exact hp hMean

/-- Spherical averaging preserves compact support for every finite time. -/
theorem rawAngularMean_hasCompactSupport (Γ : SurfaceGroup)
    (u : OrbitSurface Γ → ℂ) (hu : HasCompactSupport u) (t : ℝ) :
    HasCompactSupport (rawAngularMean Γ u t) := by
  letI := metricSpaceFromSpecification Γ (quotientGeometrySpecification Γ)
  letI : ProperSpace (OrbitSurface Γ) := quotientClassicalGeometry.proper Γ
  let o := root Γ
  have hTop := WP.V5.Local.Statements.quotient_native_topology Γ (quotientGeometrySpecification Γ)
  have hUMetric := (congrArg (fun top => @HasCompactSupport (OrbitSurface Γ) ℂ top _ u) hTop).mpr hu
  obtain ⟨R, hR⟩ := hUMetric.isBounded.subset_closedBall o
  have hROld := (congrArg (fun top => @tsupport (OrbitSurface Γ) ℂ _ top u ⊆ closedBall o R) hTop).mp hR
  have hBall := isCompact_closedBall o (R + |t|)
  have hBallOld := (congrArg (fun top => @IsCompact (OrbitSurface Γ) top (closedBall o (R + |t|))) hTop).mp hBall
  exact hBallOld.of_isClosed_subset isClosed_closure
    (rawAngularMean_tsupport_subset_closedBall Γ u t |t| R le_rfl o hROld)

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.NativeQuotient
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Spectral.HuangContinuous WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.AmbientSpectral

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))

local notation "Q" => ActualPDE.Surface l.group
local notation "μ" => ActualPDE.surfaceArea l.group
local notation "pSL" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

private theorem hasCompactSupport_comp_homeomorph {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B) (u : A → ℂ)
    (hu : HasCompactSupport u) : HasCompactSupport (u ∘ h.symm) := by
  have hSupport : Function.support (u ∘ h.symm) = h '' Function.support u := by
    ext y
    constructor
    · intro hy
      exact ⟨h.symm y, hy, h.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      simpa only [Function.mem_support, Function.comp_apply, h.symm_apply_apply] using hx
  rw [HasCompactSupport, tsupport, hSupport, ← h.image_closure]
  exact hu.image h.continuous

theorem originalNativeAngularMean_hasCompactSupport (t : ℝ) (u : Q → ℂ)
    (hu : HasCompactSupport u) : HasCompactSupport (originalNativeAngularMean Γ l t u) := by
  let e := liftHomeomorph Γ l
  have hv := hasCompactSupport_comp_homeomorph e u hu
  exact hasCompactSupport_comp_homeomorph e.symm _ (rawAngularMean_hasCompactSupport Γ _ hv t)

end WP.V5.AmbientSpectral
