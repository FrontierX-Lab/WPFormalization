import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspHorizontal

/-! Differentiation under a fixed punctured disk integral. -/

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

open MeasureTheory
open scoped Real

variable {m l : ℂ → ℝ} {n : ℕ}
local notation "U" => ball a r
def diskPush (r : ℝ) (u : E × ℂ → ℝ) (a : E) := ∫ z in D r, u (a, z)

theorem Envelope.integrable (h : Envelope a r m n u) (hi : IntegrableOn m (D r))
    {y : E} (hy : y ∈ U) : IntegrableOn (fun z => u (y, z)) (D r) := by
  obtain ⟨C, _, hc⟩ := h.estimate
  refine (hi.norm.const_mul C).mono' (disk_measurable ?_) ?_
  · intro z hz hn
    exact (h.smooth _ hy _ hz hn).continuousAt.comp (f := fun t : ℂ => (y, t))
      (by fun_prop)
  exact (disk_ae _).mono fun _ hz => hc _ hy _ hz.1 hz.2

variable [FiniteDimensional ℝ E]

theorem Envelope.h_integrable (h : Envelope a r m 1 u) (hi : IntegrableOn m (D r))
    {y : E} (hy : y ∈ U) : IntegrableOn (fun z => horizontal u (y, z)) (D r) := by
  obtain ⟨C, hc⟩ := horizontal_norm h
  refine (hi.norm.const_mul C).mono' (disk_measurable ?_) ?_
  · intro z hz hn
    have ht : ContDiffAt ℝ ∞ (horizontal u) (y, z) :=
      ((h.smooth _ hy _ hz hn).fderiv_right (by simp)).clm_comp contDiffAt_const
    exact ht.continuousAt.comp (f := fun t : ℂ => (y, t))
      (by fun_prop)
  exact (disk_ae _).mono fun _ hz => hc _ hy _ hz.1 hz.2

theorem Envelope.derivative (h : Envelope a r m 1 u) (hi : IntegrableOn m (D r))
    {y : E} (hy : y ∈ U) :
    HasFDerivAt (diskPush r u) (∫ z in D r, horizontal u (y, z)) y := by
  obtain ⟨C, hc⟩ := horizontal_norm h
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun b z => u (b, z)) (F' := fun b z => horizontal u (b, z))
    (isOpen_ball.mem_nhds hy) ?_ (h.integrable hi hy)
    (h.h_integrable hi hy).aestronglyMeasurable ?_ (hi.norm.const_mul C) ?_
  · exact (isOpen_ball.eventually_mem hy).mono fun _ hb => (h.integrable hi hb).aestronglyMeasurable
  · exact (disk_ae _).mono fun _ hz b hb => hc b hb _ hz.1 hz.2
  filter_upwards [disk_ae r] with z hz b hb
  exact ((h.smooth b hb z hz.1 hz.2).differentiableAt (by simp)).hasFDerivAt.comp b
    (hasFDerivAt_prodMk_left b z)

theorem Envelope.directional (h : Envelope a r m 1 u) (hi : IntegrableOn m (D r))
    {y : E} (hy : y ∈ U) (b : E) :
    dir b (diskPush r u) y = diskPush r (baseDir b u) y := by
  rw [dir, (h.derivative hi hy).fderiv]
  exact ContinuousLinearMap.integral_apply (h.h_integrable hi hy) b

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
