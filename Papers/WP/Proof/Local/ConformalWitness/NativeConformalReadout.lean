import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DiscGreenField
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FilledGreenLimit
import Papers.WP.Proof.Local.ConformalWitness.NativeGeodesicLaw

/-! The analytic and geodesic readout of the two actual conformal types
on the original finite-density and endpoint laws. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Filter MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff

namespace WP.V5.Local.ConformalWitness

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Local.ConformalWitness.AnchoredHull
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex

namespace AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial

/-- The existence of a conformal disk makes the Poincaré series finite at
each original basepoint. A nearby genuinely distinct original point is
used as the pole. -/
theorem actual_poincare_summable_of_filled_disk
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (z : ℍ) (hDisk : Nonempty (FilledPoint Γ ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ unitDisc)) :
    Summable (fun γ : Γ => Real.exp (-dist z (γ • z))) := by
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ
  obtain ⟨r,hr,hIso⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.exists_ball_projection_isometry Γ z
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I z
  let o : ℍ := g • axis (r/2)
  have hI : axis 0 = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext_re_im <;> simp [axis]
  have hDist : dist o z = r/2 := by
    change dist (g • axis (r/2)) z = r/2
    rw [← hg,← hI,(isometry_smul ℍ g).dist_eq,isometry_axis.dist_eq,Real.dist_eq,
      sub_zero,abs_of_pos (half_pos hr)]
  have ho : o ∈ ball z r := by rw [Metric.mem_ball,hDist]; exact half_lt_self hr
  have hz : π z ≠ π o := by
    intro he
    have h := hIso.dist_eq ⟨o,ho⟩ ⟨z,mem_ball_self hr⟩
    change dist (π o) (π z) = dist o z at h
    rw [he,dist_self,hDist] at h
    exact (half_pos hr).ne' h.symm
  obtain ⟨u,hu0,huH,huNorm⟩ := actual_normalized_green_exists_of_filled_disk Γ (π o) hDisk
  exact actual_poincare_summable_of_normalized_green Γ o z hz u hu0 huH huNorm

/-- Given the original simply-connected noncompact filling, its disk
type is precisely summability of the original Poincaré series. The
reverse direction uses the registered simply-connected uniformization. -/
theorem actual_filled_disk_iff_poincare_summable
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [SimplyConnectedSpace (FilledPoint Γ)] [NoncompactSpace (FilledPoint Γ)] (z : ℍ) :
    Nonempty (FilledPoint Γ ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ unitDisc) ↔
      Summable (fun γ : Γ => Real.exp (-dist z (γ • z))) := by
  constructor
  · exact actual_poincare_summable_of_filled_disk Γ z
  · intro hs
    obtain ⟨h0,hH,hNorm⟩ := actual_orbital_green_normalized Γ z z hs
    let o := WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ z
    exact actual_filled_biholomorphic_disc_of_green Γ o (actualOrbitalGreen Γ z)
      hH h0 (actual_green_field_tendsto_of_normalized_pole Γ o (actualOrbitalGreen Γ z) hNorm)

end AnchoredHull

variable (lift : ∀ Γ : SurfaceGroup, SL2Lift (Deck Γ))

local instance (Γ : SurfaceGroup) : DiscreteTopology (lift Γ).group :=
  CoherentLift.lift_discrete (Deck Γ) (lift Γ)

local instance (Γ : SurfaceGroup) : IsCancelSMul (lift Γ).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) (lift Γ)

/-- The almost-sure geodesic statements of Corollary 20.3 follow on the
same native local laws from the two actual filled conformal conclusions
of Theorem 20.2 and the named classical criterion. -/
theorem actual_native_geodesic_dichotomy_ae_of_filled_types
    (η : {lam : ℝ // 0 < lam} → Measure SurfaceGroup) (etaInf : Measure SurfaceGroup)
    (hFinite : ∀ lam, ∀ᵐ Γ ∂η lam,
      Nonempty (NativeFilledPoint Γ (lift Γ) ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ unitDisc))
    (hEndpoint : ∀ᵐ Γ ∂etaInf, Nonempty (NativeFilledPoint Γ (lift Γ) ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ ℂ))
    (hHTS : ∀ Γ, NativeHopfTsujiSullivanAt Γ UpperHalfPlane.I) :
    (∀ lam, ∀ᵐ Γ ∂η lam, ¬ nativeGeodesicFlowErgodic Γ) ∧
      (∀ᵐ Γ ∂etaInf, nativeGeodesicFlowErgodic Γ) := by
  constructor
  · intro lam
    filter_upwards [hFinite lam] with Γ hΓ
    obtain ⟨e⟩ := hΓ
    have hsSL := actual_poincare_summable_of_filled_disk (lift Γ).group UpperHalfPlane.I
      ⟨(actual_filledLift_biholomorphism Γ (lift Γ)).trans e⟩
    have hs := (actual_native_poincare_summable_iff_lift Γ (lift Γ) UpperHalfPlane.I).mpr hsSL
    exact fun h => (hHTS Γ).mp h hs
  · filter_upwards [hEndpoint] with Γ hΓ
    obtain ⟨e⟩ := hΓ
    exact actual_native_geodesic_ergodic_of_filled_plane Γ (lift Γ) UpperHalfPlane.I
      ⟨(actual_filledLift_biholomorphism Γ (lift Γ)).trans e⟩ (hHTS Γ)

end WP.V5.Local.ConformalWitness
