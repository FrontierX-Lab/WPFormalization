import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickFactorArea

/-! Comparison after forgetting punctures. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits


open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling

open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Spectral.ActualCuspCountProof
open Physical.Liouville
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ


variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

theorem map_immerses {g : ℂ → FilledPoint Γ} {z : ℂ}
    (E : FilledPoint Γ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ FilledPoint Δ)
    (hg : Immerses Γ g z) : Immerses Δ (E ∘ g) z := by
  obtain ⟨hd, t, ht, he⟩ := hg
  refine ⟨(E.contMDiff _).comp z hd, t ∘ E.symm, ?_, ?_⟩
  · exact ht.comp_of_eq (E.symm.contMDiff _) (E.symm_apply_apply _)
  filter_upwards [he] with w hw
  simpa only [Function.comp_apply,E.symm_apply_apply] using hw

theorem map_decreases {g : ℂ → FilledPoint Γ} {z : ℂ}
    (E : FilledPoint Γ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ FilledPoint Δ)
    (he : ∀ q, E (oldPoint Γ q) ∈ range (oldPoint Δ))
    (hg : Immerses Γ g z) (ho : g z ∈ range (oldPoint Γ)) :
    Real.exp (areaLog (E ∘ g) z) ≤ 16 * Real.exp (areaLog g z) := by
  obtain ⟨a,ha⟩ := regular_area hg ho
  have hp := ha.self_of_nhds.2.2.1
  let t := fun v => a v - a z
  let B := fun w : ℂ => E (oldPoint Γ (π₀ (UpperHalfPlane.ofComplex (w + a z))))
  have hb : ∀ w ∈ ball (0 : ℂ) (a z).im, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ B w := by
    intro w hw
    have hv := (neg_le_abs w.im).trans_lt ((Complex.abs_im_le_norm w).trans_lt
      (mem_ball_zero_iff.mp hw))
    have hi : 0 < (w + a z).im := by rw [Complex.add_im]; linarith
    have hs : ContDiffAt ℂ ω (fun v => v + a z) w :=
      contDiffAt_id.add contDiffAt_const
    have ht := (UpperHalfPlane.contMDiffAt_ofComplex hi).comp w
      hs.contMDiffAt
    exact ((E.contMDiff.comp ((oldPoint_analytic Γ).comp
      (OrbitSurface.analytic_projection Γ))) _).comp w ht |>.of_le (by simp)
  have ht : E ∘ g =ᶠ[𝓝 z] B ∘ t := by
    filter_upwards [ha] with w hw
    obtain ⟨v,hv,hv'⟩ := hw.2.2.2.2
    simp only [Function.comp_apply,B,t,sub_add_cancel,← hv,UpperHalfPlane.ofComplex_apply,hv']
  have hs := factor_area Δ hp.1 B hb (fun _ _ => he _)
    (map_immerses Γ Δ E hg) ht (hp.2.1.sub_const _) (sub_self _)
  refine hs.trans (le_of_eq ?_)
  dsimp [t]
  rw [deriv_sub_const,← hp.2.2]
  have hh := hp.1
  field_simp
  ring

end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
