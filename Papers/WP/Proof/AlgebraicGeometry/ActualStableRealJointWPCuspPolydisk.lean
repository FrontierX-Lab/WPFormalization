import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspLeafEquation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFamily

/-! Pass from the moving marked section to a single product of disks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

open ComplexEtale Boundary
variable {d : ℕ} {u : Model d × ℂ → ℝ} {a : Model d}
local notation "Z" => (ver (Model d) 1, ver (Model d) Complex.I)

theorem cusp_radii (hc : ∀ᶠ y in 𝓝 a, CompleteCusp (fun w => u (y, w)) 0)
    (h : ∀ᶠ p in 𝓝 (a, (0 : ℂ)), p.2 ≠ 0 →
      ContDiffAt ℝ ∞ u p ∧ Equation Z (asComplex u) p) :
    ∃ r : ℝ, 0 < r ∧ Regular a r r u ∧
      ∀ y ∈ ball a r, CompleteDisk r (fun z => u (y, z)) := by
  have hh := h.eventually_nhds.and ((continuous_fst.tendsto (a, (0 : ℂ))).eventually hc)
  obtain ⟨r, hr, hk⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hh
  have h₀ (y : Model d) (hy : y ∈ closedBall a r) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :
      (y, z) ∈ closedBall (a, (0 : ℂ)) r := by
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le (mem_closedBall.mp hy) (mem_closedBall.mp hz)
  have ht : Regular a r r u := by
    intro y hy z hz hn
    have he : ∀ᶠ q in 𝓝 (y, z), q.2 ≠ 0 :=
      (continuous_snd.tendsto (y, z)).eventually (eventually_ne_nhds hn)
    exact (he.mp (hk (h₀ y hy z hz)).1).mono fun _ hq => hq.1
  refine ⟨r, hr, ht, fun y hy => ?_⟩
  have hy' := ball_subset_closedBall hy
  apply finished_disk (u := u) (hk (h₀ y hy' 0 (mem_closedBall_self hr.le))).2
  intro z hz hn
  exact ⟨ht _ hy' _ hz hn, ((hk (h₀ y hy' z hz)).1.self_of_nhds hn).2⟩

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
