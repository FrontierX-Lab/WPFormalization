import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingDiskOrbit

/-! The centered disk coordinates are holomorphic with explicit two-sided inverse. -/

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

def diskLift (S : SL₂) (z : ℂ) := S • UpperHalfPlane.ofComplex (inverseCayley z)

def diskRead (T : SL₂) (w : ℍ) := cayley (T • w)

theorem diskRead_mem (w : ℍ) : diskRead T w ∈ Disk :=
  mem_ball_zero_iff.mpr (cayley_norm_lt_one _)

theorem diskRead_lift {z : ℂ} (hz : z ∈ Disk) : diskRead S⁻¹ (diskLift S z) = z := by
  have he : UpperHalfPlane.ofComplex (inverseCayley z) = cayleyHomeomorph.symm ⟨z, hz⟩ :=
    UpperHalfPlane.ofComplex_apply (cayleyHomeomorph.symm ⟨z, hz⟩)
  rw [diskRead, diskLift, inv_smul_smul, he]
  exact congrArg Subtype.val (cayleyHomeomorph.apply_symm_apply ⟨z, hz⟩)

theorem diskLift_read (w : ℍ) : diskLift T⁻¹ (diskRead T w) = w := by
  rw [diskLift, diskRead, disk_source, inv_smul_smul]

theorem diskLift_analytic {z : ℂ} (hz : z ∈ Disk) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (diskLift S) z := by
  have hp := mem_ball_zero_iff.mp hz
  have ha : ContDiffAt ℂ ω inverseCayley z := by
    unfold inverseCayley
    exact (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
      (contDiffAt_const.sub contDiffAt_id) (one_sub_ne_zero_of_norm_lt_one _ hp)
  have ht := (UpperHalfPlane.contMDiffAt_ofComplex (inverseCayley_im_pos _ hp)).comp z
    ha.contMDiffAt
  have hs : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w : ℍ => S • w) :=
    UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ S) (by simp)
  exact (hs _).comp z ht

theorem diskRead_analytic (w : ℍ) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (diskRead T) w := by
  have h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w : ℍ => T • w) :=
    UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ T) (by simp)
  have ha : ContDiffAt ℂ ω (fun z : ℂ => (z - Complex.I) / (z + Complex.I)) ↑(T • w) :=
    (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.add contDiffAt_const)
      (cayley_denominator_ne_zero _)
  have he := ha.contMDiffAt.comp w ((UpperHalfPlane.contMDiff_coe.comp h) w)
  exact he

theorem diskLift_smooth {z : ℂ} (hz : z ∈ Disk) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (diskLift S) z :=
  (diskLift_analytic S hz).of_le (by simp)

theorem diskRead_smooth (w : ℍ) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (diskRead T) w :=
  (diskRead_analytic T w).of_le (by simp)

theorem trace_square_one {R : CofiniteSurfaceGroup} {ρ : FN.Representation R}
    {A : SL₂} (hA : proj A = ρ.hom 1) : Matrix.trace A.val ^ 2 = 4 := by
  rw [map_one, ← map_one proj] at hA
  rcases sl_mk_eq_sign A 1 hA with h | h
  · rw [h]
    norm_num [Matrix.trace_fin_two]
  rw [h, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]
  norm_num [Matrix.trace_fin_two]

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
