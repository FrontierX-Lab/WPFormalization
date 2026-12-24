import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingMarking

/-! Center the comparison of two marking lifts on the unit disc. -/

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

def diskMove (S T : SL₂) (F₀ F : ℍ ≃ₜ ℍ) (z : ℂ) : ℂ :=
  cayley (T • F (F₀.symm (S • UpperHalfPlane.ofComplex (inverseCayley z))))

def diskOrbit (S A₀ : SL₂) (b : ℍ) (i : Fin 4) : ℂ :=
  cayley (S⁻¹ • (A₀ ^ i.val • b))

def diskCenter (F₀ F : ℍ ≃ₜ ℍ) (b : ℍ) : SL₂ := (F (F₀.symm b)).toSL2R⁻¹

theorem diskCenter_apply (b : ℍ) : diskCenter F₀ F b • F (F₀.symm b) = i₀ :=
  inv_smul_eq_iff.mpr (UpperHalfPlane.toSL2R_smul_I _).symm

theorem disk_source (z : ℍ) :
    UpperHalfPlane.ofComplex (inverseCayley (cayley z)) = z := by
  have h : inverseCayley (cayley z) = (z : ℂ) :=
    congrArg UpperHalfPlane.coe (cayleyHomeomorph.symm_apply_apply z)
  rw [h, UpperHalfPlane.ofComplex_apply]

theorem diskMove_zero (hS : S • i₀ = b) (hT : T • F (F₀.symm b) = i₀) :
    diskMove S T F₀ F 0 = 0 := by
  have h : cayley i₀ = 0 := by simp [cayley]
  rw [← h, diskMove, disk_source, hS, hT, h]

theorem diskMove_mem (z : ℂ) : ‖diskMove S T F₀ F z‖ < 1 :=
  cayley_norm_lt_one _

theorem diskMove_homeo : ∃ H : Disk ≃ₜ Disk, ∀ z, (H z : ℂ) = diskMove S T F₀ F z := by
  let H := cayleyHomeomorph.symm.trans ((Homeomorph.smul S).trans
    (F₀.symm.trans (F.trans ((Homeomorph.smul T).trans cayleyHomeomorph))))
  refine ⟨H, fun z => ?_⟩
  have hz : UpperHalfPlane.ofComplex (inverseCayley z) = cayleyHomeomorph.symm z :=
    UpperHalfPlane.ofComplex_apply (cayleyHomeomorph.symm z)
  rw [diskMove, hz]
  rfl

theorem diskOrbit_mem (S A₀ : SL₂) (b : ℍ) (i : Fin 4) : ‖diskOrbit S A₀ b i‖ < 1 :=
  cayley_norm_lt_one _

theorem diskOrbit_source (S A₀ : SL₂) (b : ℍ) (i : Fin 4) :
    S • UpperHalfPlane.ofComplex (inverseCayley (diskOrbit S A₀ b i)) = A₀ ^ i.val • b := by
  rw [diskOrbit, disk_source, smul_inv_smul]

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
