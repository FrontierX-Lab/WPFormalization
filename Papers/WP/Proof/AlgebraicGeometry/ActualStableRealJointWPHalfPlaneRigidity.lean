import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDiscMatrix

/-! The orientation-preserving conformal automorphisms of the upper half-plane are Möbius. -/

noncomputable section
set_option autoImplicit false

open Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Disc

open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicArea
open scoped MatrixGroups UpperHalfPlane Manifold
local notation "i₀" => UpperHalfPlane.I

theorem half_plane_rigidity (F : ℍ ≃ₜ ℍ) (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F)
    (hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F.symm) : ∃ A : SL(2, ℝ), ∀ z : ℍ, F z = A • z := by
  obtain ⟨B, hb⟩ := MulAction.exists_smul_eq (M := SL(2, ℝ)) (F i₀) i₀
  have h (A : SL(2, ℝ)) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℍ => A • z) :=
    UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ A) (by simp)
  let E := F.trans (Homeomorph.smul B)
  have hh : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω E := (h B).comp hf
  have h' : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω E.symm := hg.comp (h B⁻¹)
  obtain ⟨c, hc, he⟩ := disc_rotation E hh h' hb
  obtain ⟨A, ha⟩ := matrix_rotation hc
  refine ⟨B⁻¹ * A, fun z => ?_⟩
  have hs : B • F z = A • z :=
    cayleyHomeomorph.injective (Subtype.ext ((he z).trans (ha z).symm))
  rw [mul_smul, ← hs, inv_smul_smul]

end Physical.Disc
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
