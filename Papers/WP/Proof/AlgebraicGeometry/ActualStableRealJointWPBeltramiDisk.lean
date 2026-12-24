import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiResidualFamily

/-! Squared traces of deformed disk holonomy vary real analytically. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicArea
open scoped MatrixGroups UpperHalfPlane

local notation "𝔻₀" => ball (0 : ℂ) 1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {H : E → ℂ → ℂ} {μ : E → Coeff} {r : ℝ}

theorem trace_disk (hμ : AnalyticAt ℝ μ x) (h₀ : μ x = 0) (hr : 0 < r)
    (hs : ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ y z = 0)
    (h : ∀ᶠ y in 𝓝 x,
      (∀ᵐ z, z ∈ 𝔻₀ → dbar (H y) z = μ y z * dz (H y) z) ∧
      H y 0 = 0 ∧ (∀ z ∈ 𝔻₀, ContDiffAt ℝ 1 (H y) z) ∧
      (∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ (H y) z) ∧
      deriv (H y) 0 ≠ 0 ∧ (∃ u : ↥𝔻₀ ≃ₜ ↥𝔻₀, ∀ z : ↥𝔻₀, H y z.val = (u z).val))
    (A : E → SL(2, ℝ)) (z : Fin 4 → ℂ) (hz : ∀ i, ‖z i‖ < 1)
    (hne : z 1 ≠ z 0 ∧ z 3 ≠ z 2)
    (hg : ∀ i, ∀ᶠ v : E × ℂ in 𝓝 (x, z i), DifferentiableAt ℂ (H v.1) v.2)
    (hm : ∀ᶠ y in 𝓝 x, ∃ (T : SL(2, ℝ)) (w : ℍ),
      ∀ i, H y (z i) = cayley (T • (A y ^ i.val • w))) :
    AnalyticAt ℝ (fun y => Matrix.trace (A y).val ^ 2) x := by
  obtain ⟨_, _, _, _, hd, u, hu⟩ := h.self_of_nhds
  have hi (i j : Fin 4) (hne' : z i ≠ z j) : H x (z i) ≠ H x (z j) :=
    fun e => hne' (univalent hu (mem_ball_zero_iff.mpr (hz i))
      (mem_ball_zero_iff.mpr (hz j)) e)
  exact trace_differences A (fun y i => H y (z i)) (scale ∘ H)
    ⟨hi _ _ hne.1, hi _ _ hne.2⟩ ((map_ne_zero conj).mpr hd)
    (fun i j => scaled_difference hμ h₀ hr hs h (hz j) (hz i) (hg j) (hg i)) hm

end WP.Analysis.PlanarRegularity.Beltrami
