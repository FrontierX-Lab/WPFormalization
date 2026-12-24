import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPotential

/-! Stokes on a parametrized square for the actual real matrix trace form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped Matrix.Norms.Elementwise
namespace Holonomy.Goldman
namespace Periods


def line (a b : ℝ → Mat) : ℝ := ∫ t in (0:ℝ)..1, trace (a t) (deriv b t)

def surface (F G : Square → Mat) : ℝ := ∫ t in (0:ℝ)..1, ∫ s in (0:ℝ)..1, flux F G (t,s)

variable {F G : Square → Mat}

theorem edge {c : ℝ → Square} {v : Square} (k : ContDiff ℝ ∞ G)
    (hc : ∀ t, HasDerivAt c v t) :
    line (F ∘ c) (G ∘ c) = ∫ t in (0:ℝ)..1, potential F G v (c t) := by
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [((k.differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt t (hc t)).deriv]
  rfl

theorem stokes (h : ContDiff ℝ ∞ F) (k : ContDiff ℝ ∞ G) :
    surface F G =
      line (F ∘ fun t => (t,0)) (G ∘ fun t => (t,0)) +
      line (F ∘ fun t => (1,t)) (G ∘ fun t => (1,t)) -
      line (F ∘ fun t => (t,1)) (G ∘ fun t => (t,1)) -
      line (F ∘ fun t => (0,t)) (G ∘ fun t => (0,t)) := by
  let f := potential F G j
  let g := -potential F G e
  have hf : ContDiff ℝ ∞ f := potential_smooth h k _
  have hg : ContDiff ℝ ∞ g := (potential_smooth h k _).neg
  have he : (fun x => fderiv ℝ f x (1,0) + fderiv ℝ g x (0,1)) = flux F G :=
    funext (differential h k)
  have hi : IntegrableOn (flux F G)
      ((Set.uIcc (0:ℝ) 1) ×ˢ (Set.uIcc (0:ℝ) 1)) volume :=
      (flux_continuous h k).continuousOn.integrableOn_compact
    ((isCompact_uIcc (a := (0 : ℝ)) (b := 1)).prod (isCompact_uIcc (a := (0 : ℝ)) (b := 1)))
  rw [← he] at hi
  have ht := integral2_divergence_prod_of_hasFDerivAt f g (fderiv ℝ f) (fderiv ℝ g)
    0 0 1 1 hf.continuous.continuousOn hg.continuous.continuousOn
    (fun x _ => (hf.differentiable (by simp) x).hasFDerivAt)
    (fun x _ => (hg.differentiable (by simp) x).hasFDerivAt) hi
  have h₁ (s t : ℝ) : HasDerivAt (fun r => (r,s)) e t :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have h₂ (s t : ℝ) : HasDerivAt (fun r => (s,r)) j t :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  unfold surface
  rw [← he,ht,edge k (h₁ 0),edge k (h₂ 1),edge k (h₁ 1),edge k (h₂ 0)]
  simp only [f,g,Pi.neg_apply,intervalIntegral.integral_neg]
  ring

end Periods
end Holonomy.Goldman
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
