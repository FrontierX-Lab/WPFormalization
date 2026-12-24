import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspShellBounds

/-! Each compact set avoiding zero is eventually outside the moving cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open MeasureTheory
open scoped Real ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s



theorem annulus_away {L : Set ℂ} (hL : IsCompact L) (hz : 0 ∉ L) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ L, annulus (n + 1) =ᶠ[𝓝 z] 1 := by
  have hs : ContinuousOn (fun z => ‖logSquare z‖) L :=
    fun z h => (log_square_smooth (show z ≠ 0 from fun he => hz (he ▸ h))).continuousAt.norm
      |>.continuousWithinAt
  obtain ⟨M, hM⟩ := hL.bddAbove_image hs
  obtain ⟨N, hN⟩ := exists_nat_gt M
  filter_upwards [eventually_ge_atTop N] with n hn
  intro z h
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hb : ‖logSquare z‖ ≤ M := hM (mem_image_of_mem _ h)
  have ht : ‖logSquare z / (n + 1)‖ < 1 := by
    rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1),
      div_lt_iff₀ (by positivity)]
    linarith
  have hv : z ≠ 0 := fun he => hz (he ▸ h)
  apply (annulus_near _ hv).trans
  exact ((log_square_smooth hv).continuousAt.div_const _).eventually (profile_one ht)

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
