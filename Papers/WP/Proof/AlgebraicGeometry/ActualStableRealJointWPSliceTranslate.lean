import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceRegular

/-! Moving a compact disk integral back to the original fibre coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set MeasureTheory
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Slice
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {f w : E × ℂ → ℝ}

theorem SmoothIntegral.add {g : E × ℂ → ℝ} (hf : SmoothIntegral a f)
    (hg : SmoothIntegral a g) : SmoothIntegral a (f + g) := by
  refine ⟨(hf.1.and hg.1).mono fun _ h => h.1.add h.2, ?_⟩
  apply (hf.2.add hg.2).congr_of_eventuallyEq
  filter_upwards [hf.1, hg.1] with y hy hy'
  exact integral_add hy hy'

def shift (σ : E → ℂ) (p : E × ℂ) := (p.1, σ p.1 + p.2)

theorem translated (σ : E → ℂ) (h : SmoothIntegral a (f ∘ shift σ)) :
    SmoothIntegral a f := by
  constructor
  · filter_upwards [h.1] with y hy
    exact ((measurePreserving_add_left (volume : Measure ℂ) (σ y)).integrable_comp_emb
      (Homeomorph.addLeft (σ y)).measurableEmbedding (g := fun z => f (y, z))).mp hy
  have he : push f = push (f ∘ shift σ) := by
    funext y
    exact (integral_add_left_eq_self (fun z => f (y, z)) (σ y)).symm
  rw [he]
  exact h.2

theorem supported {r : ℝ} (hr : 0 < r)
    (hs : ∀ p : E × ℂ, r < ‖p.2‖ → f p = 0)
    (hi : ∀ y ∈ ball a r, IntegrableOn (fun z => f (y, z)) (closedBall (0 : ℂ) r))
    (hd : ContDiffOn ℝ ∞ (fun y => ∫ z in closedBall (0 : ℂ) r, f (y, z)) (ball a r)) :
    SmoothIntegral a f := by
  have hz (y : E) (z : ℂ) (hn : z ∉ closedBall (0 : ℂ) r) : f (y, z) = 0 :=
    hs (y, z) (lt_of_not_ge (fun he => hn (mem_closedBall_zero_iff.mpr he)))
  refine ⟨(isOpen_ball.eventually_mem (mem_ball_self (x := a) hr)).mono fun y hy =>
    (hi y hy).integrable_of_forall_notMem_eq_zero (hz y), ?_⟩
  apply (hd.contDiffAt (ball_mem_nhds a hr)).congr_of_eventuallyEq
  exact Eventually.of_forall fun y =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hz y)).symm

end Slice
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
