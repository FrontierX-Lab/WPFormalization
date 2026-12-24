import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspBaseDir

/-! The planar Laplacian on the actual vertical slice. -/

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

def leafLap (u : E × ℂ → ℝ) (p : E × ℂ) :=
  Δ (fun z => u (p.1, z)) p.2

theorem fibre_deriv (hu : ContDiffAt ℝ ∞ u p) (b : ℂ) :
    dir b (fun z => u (p.1, z)) p.2 = dir (ver E b) u p := by
  have hf : HasFDerivAt (fun z : ℂ => (p.1, z)) (ContinuousLinearMap.inr ℝ E ℂ) p.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have h := (hu.differentiableAt (by simp)).hasFDerivAt.comp p.2 hf
  change fderiv ℝ (u ∘ fun z => (p.1, z)) p.2 b = _
  rw [h.fderiv]
  rfl

theorem fibre_second (hu : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ u q) (b : ℂ) :
    dir b (dir b (fun z => u (p.1, z))) p.2 = dir (ver E b) (dir (ver E b) u) p := by
  have ht : Tendsto (fun z : ℂ => (p.1, z)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : dir b (fun z => u (p.1, z)) =ᶠ[𝓝 p.2] fun z => dir (ver E b) u (p.1, z) :=
    (ht.eventually hu).mono fun _ h => fibre_deriv h b
  have hd : ContDiffAt ℝ ∞ (dir (ver E b) u) p :=
    (hu.self_of_nhds.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact (congrArg (fun T : ℂ →L[ℝ] ℝ => T b) (he.fderiv_eq (𝕜 := ℝ))).trans (fibre_deriv hd b)

theorem leaf_formula (hu : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ u q) :
    leafLap u p = dir (ver E 1) (dir (ver E 1) u) p +
      dir (ver E Complex.I) (dir (ver E Complex.I) u) p := by
  have h : ContDiffAt ℝ ∞ (fun z => u (p.1, z)) p.2 :=
    hu.self_of_nhds.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  exact (planar h).trans (congrArg₂ (· + ·) (fibre_second hu 1) (fibre_second hu Complex.I))

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
