import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspJetAlgebra

/-! Base differentiation commutes with the Laplacian on a smooth leaf. -/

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s

variable {p : E × ℂ}

theorem smooth_direction (h : ContDiffAt ℝ ∞ u p) (b : E × ℂ) :
    ContDiffAt ℝ ∞ (dir b u) p :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem commute_direction (h : ContDiffAt ℝ ∞ u p) (b c : E × ℂ) :
    dir b (dir c u) p = dir c (dir b u) p := by
  rw [second_dir h, second_dir h, h.isSymmSndFDerivAt (by simp) b c]

theorem commute_twice (hu : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ u q) (b c : E × ℂ) :
    dir c (dir c (dir b u)) p = dir b (dir c (dir c u)) p := by
  have he : dir c (dir b u) =ᶠ[𝓝 p] dir b (dir c u) :=
    hu.mono fun _ h => commute_direction h c b
  exact (congrArg (fun f : (E × ℂ) →L[ℝ] ℝ => f c) (he.fderiv_eq (𝕜 := ℝ))).trans
    (commute_direction (smooth_direction hu.self_of_nhds c) c b)

theorem commute_lap (hu : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ u q) (b : E) :
    leafLap (baseDir b u) p = baseDir b (leafLap u) p := by
  let F := fun t : ℂ => dir (ver E t) (dir (ver E t) u)
  have hd (t : ℂ) : DifferentiableAt ℝ (F t) p :=
    (smooth_direction (smooth_direction hu.self_of_nhds _) _).differentiableAt (by simp)
  have he : leafLap u =ᶠ[𝓝 p] F 1 + F Complex.I :=
    hu.eventually_nhds.mono fun _ h => leaf_formula h
  rw [leaf_formula (u := baseDir b u) (hu.mono fun _ h => smooth_direction h (b, 0))]
  simp only [baseDir, commute_twice hu]
  change dir (b, 0) (F 1) p + dir (b, 0) (F Complex.I) p = dir (b, 0) (leafLap u) p
  simp only [dir, he.fderiv_eq (𝕜 := ℝ), fderiv_add (hd _) (hd _), _root_.add_apply]

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
