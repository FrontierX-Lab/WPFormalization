import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceTranslate

/-! Separate a moving disk by a smooth cutoff in the translated coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set MeasureTheory
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Slice
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : E} {f w : E × ℂ → ℝ}

def Inner (a : E) (f : E × ℂ → ℝ) (σ : E → ℂ) (R : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ R → ∀ χ : E × ℂ → ℝ,
    (∀ p ∈ closedBall (a, (0 : ℂ)) r, ContDiffAt ℝ ∞ χ p) →
    let F := fun p => χ p * f (shift σ p)
    (∀ y ∈ ball a r, IntegrableOn (fun z => F (y, z)) (closedBall (0 : ℂ) r)) ∧
    ContDiffOn ℝ ∞ (fun y => ∫ z in closedBall (0 : ℂ) r, F (y, z)) (ball a r)

def localPart (σ : E → ℂ) (ψ : ℂ → ℝ) (g : E × ℂ → ℝ) (p : E × ℂ) :=
  ψ (p.2 - σ p.1) * g p

omit [FiniteDimensional ℝ E] in
theorem inner_part {σ : E → ℂ} {R r : ℝ} (hr : 0 < r) (hr' : r ≤ R)
    (hs : ∀ y ∈ closedBall a r, ContDiffAt ℝ ∞ σ y)
    (hw : ContDiff ℝ ∞ w) (hi : Inner a f σ R)
    (ψ : ℂ → ℝ) (hd : ContDiff ℝ ∞ ψ) (hp : tsupport ψ ⊆ ball 0 r) :
    SmoothIntegral a (localPart σ ψ (w * f)) := by
  let χ := fun p : E × ℂ => ψ p.2 * w (shift σ p)
  have hχ (p : E × ℂ) (h : p ∈ closedBall (a, (0 : ℂ)) r) : ContDiffAt ℝ ∞ χ p := by
    rw [mem_closedBall, Prod.dist_eq] at h
    have h₁ := hs p.1 (mem_closedBall.mpr (le_of_max_le_left h))
    have h₂ : ContDiffAt ℝ ∞ (shift σ) p :=
      contDiffAt_fst.prodMk ((h₁.comp p contDiffAt_fst).add contDiffAt_snd)
    exact (hd.comp contDiff_snd).contDiffAt.mul (hw.contDiffAt.comp p h₂)
  obtain ⟨hu, hv⟩ := hi r hr hr' χ hχ
  apply translated σ
  have he : localPart σ ψ (w * f) ∘ shift σ = fun p => χ p * f (shift σ p) := by
    funext p
    simp [localPart, χ, shift, mul_assoc]
  rw [he]
  refine supported hr ?_ hu hv
  intro p h
  have hz : p.2 ∉ tsupport ψ := fun ht => h.not_ge (mem_ball_zero_iff.mp (hp ht)).le
  simp only [χ, image_eq_zero_of_notMem_tsupport hz, zero_mul]

end Slice
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
