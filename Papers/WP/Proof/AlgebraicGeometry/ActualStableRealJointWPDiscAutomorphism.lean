import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDiscSchwarz
import Papers.WP.Proof.Geometry.CayleyAreaChange
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-! Cayley coordinates of a holomorphic half-plane automorphism fixing the origin of the disc. -/

noncomputable section
set_option autoImplicit false

open Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Disc

open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicArea
open scoped MatrixGroups UpperHalfPlane Manifold
local notation "i₀" => UpperHalfPlane.I

def coord (f : ℍ → ℍ) (w : ℂ) : ℂ := cayley (f (UpperHalfPlane.ofComplex (inverseCayley w)))

theorem coord_at (f : ℍ → ℍ) (v : ℍ) : coord f (cayley v) = cayley (f v) := by
  have he : inverseCayley (cayley v) = (v : ℂ) :=
    congrArg UpperHalfPlane.coe (cayleyHomeomorph.symm_apply_apply v)
  rw [coord, he, UpperHalfPlane.ofComplex_apply]

theorem coord_smooth (f : ℍ → ℍ) (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) :
    DifferentiableOn ℂ (coord f) (ball 0 1) := by
  intro w hw
  have hp := mem_ball_zero_iff.mp hw
  have ha : ContDiffAt ℂ ω inverseCayley w := by
    unfold inverseCayley
    exact (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
      (contDiffAt_const.sub contDiffAt_id) (one_sub_ne_zero_of_norm_lt_one _ hp)
  have ht := (UpperHalfPlane.contMDiffAt_ofComplex (inverseCayley_im_pos _ hp)).comp w
    ha.contMDiffAt
  have he := ((UpperHalfPlane.contMDiff_coe.comp hf) _).comp w ht
  have hd := he.contDiffAt.analyticAt.differentiableAt
  exact ((hd.sub_const _).div (hd.add_const _) (cayley_denominator_ne_zero
    _)).differentiableWithinAt

theorem coord_fixes (f : ℍ → ℍ) (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) (h : f i₀ = i₀) :
    FixesCentre (coord f) := by
  refine ⟨coord_smooth f hf, fun w _ => mem_ball_zero_iff.mpr (cayley_norm_lt_one _), ?_⟩
  have hz : cayley i₀ = 0 := by simp [cayley]
  rw [← hz, coord_at, h]

theorem disc_rotation (F : ℍ ≃ₜ ℍ) (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F)
    (hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F.symm) (h : F i₀ = i₀) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z : ℍ, cayley (F z) = cayley z * c := by
  have he : F.symm i₀ = i₀ := (F.symm_apply_eq.mpr h.symm)
  have hl : Set.LeftInvOn (coord F.symm) (coord F) (ball 0 1) := by
    intro w hw
    let v := cayleyHomeomorph.symm ⟨w, hw⟩
    have hv : cayley v = w := congrArg Subtype.val (cayleyHomeomorph.apply_symm_apply ⟨w, hw⟩)
    rw [← hv, coord_at, coord_at, F.symm_apply_apply]
  obtain ⟨c, hc, ha⟩ := rotation (coord_fixes _ hf h) (coord_fixes _ hg he) hl
  refine ⟨c, hc, fun z => ?_⟩
  rw [← coord_at, ha _ (mem_ball_zero_iff.mpr (cayley_norm_lt_one z))]

end Physical.Disc
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
