import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusCayley

/-! Schwarz–Pick on the upper half-plane in the actual developing charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I
local notation "Disk" => Metric.ball (0 : ℂ) 1
variable (S T : SL(2, ℝ)) (F₀ F : ℍ ≃ₜ ℍ) {b : ℍ}

open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Local.BorderedSource WP.V5.Spectral.ParabolicPairProof

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open scoped Real

theorem schwarz_pick {H : ℍ → ℍ} (hh : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ H) (u v : ℍ) :
    dist (H u) (H v) ≤ dist u v := by
  let A := u.toSL2R
  let B := (H u).toSL2R⁻¹
  let k := diskRead B ∘ H ∘ diskLift A
  have ha : A • i₀ = u := UpperHalfPlane.toSL2R_smul_I u
  have hb : B • H u = i₀ := inv_smul_eq_iff.mpr (UpperHalfPlane.toSL2R_smul_I _).symm
  have hk : DifferentiableOn ℂ k Disk := by
    intro z hz
    have hd := (diskRead_smooth B _).comp z ((hh _).comp z (diskLift_smooth A hz))
    exact ((contMDiffAt_iff_contDiffAt.mp hd).differentiableAt (by simp)).differentiableWithinAt
  have hm : MapsTo k Disk (closedBall 0 1) := fun z _ =>
    ball_subset_closedBall (diskRead_mem B _)
  have h₀ : k 0 = 0 := by
    have h : cayley i₀ = 0 := by simp [cayley]
    rw [← h, show k = diskRead B ∘ H ∘ diskLift A from rfl]
    simp only [Function.comp_apply, diskRead, diskLift, disk_source, ha, hb]
  have hw := Complex.norm_le_norm_of_mapsTo_ball hk hm h₀ (cayley_norm_lt_one (A⁻¹ • v))
  have hc : k (cayley (A⁻¹ • v)) = cayley (B • H v) := by
    simp only [k, Function.comp_apply, diskRead, diskLift, disk_source, smul_inv_smul]
  rw [hc] at hw
  have hs := cayley_mono hw
  rwa [← hb, (isometry_smul ℍ B).dist_eq,
    show B • H u = A⁻¹ • u by rw [hb, inv_smul_eq_iff.mpr ha.symm],
    (isometry_smul ℍ A⁻¹).dist_eq] at hs

theorem annulus_length {a : ℝ} (ha : 0 ≤ a) {g : PSL2} {H : ℍ → ℍ}
    (hh : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ H)
    (he : ∀ z : ℍ, H (diagonal a • z) = g • H z) : physicalLength g ≤ a := by
  have h₀ : BddBelow (range fun z : ℍ => dist z (g • z)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact dist_nonneg
  have hp : physicalLength g ≤ dist (H (axis 0)) (g • H (axis 0)) :=
    csInf_le h₀ ⟨_, rfl⟩
  rw [← he] at hp
  refine hp.trans ((schwarz_pick hh _ _).trans ?_)
  rw [diagonal_axis, isometry_axis.dist_eq, zero_add, Real.dist_eq, zero_sub,
    abs_neg, abs_of_nonneg ha]

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
