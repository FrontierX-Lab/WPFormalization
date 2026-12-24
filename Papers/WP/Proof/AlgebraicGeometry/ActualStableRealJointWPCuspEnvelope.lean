import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFourOrders

/-! Uniform majorants for the partial derivatives of a weighted integrand. -/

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
def Estimate (a : E) (r : ℝ) (m : ℂ → ℝ) (u : E × ℂ → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ y ∈ ball a r, ∀ z ∈ D r, z ≠ 0 → ‖u (y, z)‖ ≤ A * ‖m z‖

def Envelope (a : E) (r : ℝ) (m : ℂ → ℝ) : ℕ → (E × ℂ → ℝ) → Prop
  | 0, u => Estimate a r m u ∧
    ∀ y ∈ ball a r, ∀ z ∈ D r, z ≠ 0 → ContDiffAt ℝ ∞ u (y, z)
  | n + 1, u => Envelope a r m n u ∧ ∀ b, Envelope a r m n (baseDir b u)

theorem Envelope.previous (h : Envelope a r m (n + 1) u) : Envelope a r m n u := h.1

theorem Envelope.base (h : Envelope a r m (n + 1) u) (b : E) :
    Envelope a r m n (baseDir b u) := h.2 b

theorem Envelope.estimate (h : Envelope a r m n u) : Estimate a r m u := by
  induction n with
  | zero => exact h.1
  | succ n ih => exact ih h.previous

theorem Envelope.smooth (h : Envelope a r m n u) :
    ∀ y ∈ U, ∀ z ∈ D r, z ≠ 0 → ContDiffAt ℝ ∞ u (y, z) := by
  induction n with
  | zero => exact h.2
  | succ n ih => exact ih h.previous

theorem Envelope.near (h : Envelope a r m n u) {y : E} (hy : y ∈ U)
    {z : ℂ} (hz : z ∈ D r) (hn : z ≠ 0) :
    ∀ᶠ p in 𝓝 (y, z), DifferentiableAt ℝ u p :=
  (((h.smooth _ hy _ hz hn).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually
    (by simp)).mono fun _ hp => hp.differentiableAt (by simp)

theorem Envelope.congr (h : Envelope a r m n u)
    (he : ∀ y ∈ U, ∀ z ∈ D r, z ≠ 0 → u =ᶠ[𝓝 (y, z)] v) :
    Envelope a r m n v := by
  induction n generalizing u v with
  | zero =>
    obtain ⟨A, ha, hu⟩ := h.estimate
    refine ⟨⟨A, ha, ?_⟩, ?_⟩
    · intro y hy z hz hn
      rw [← (he _ hy _ hz hn).self_of_nhds]
      exact hu _ hy _ hz hn
    intro y hy z hz hn
    exact (h.smooth _ hy _ hz hn).congr_of_eventuallyEq (he _ hy _ hz hn).symm
  | succ n ih =>
    refine ⟨ih h.previous he, fun b => ih (h.base b) ?_⟩
    intro y hy z hz hn
    exact (he _ hy _ hz hn).eventuallyEq_nhds.mono fun _ hq =>
      congrArg (fun f : (E × ℂ) →L[ℝ] ℝ => f (b, 0)) (hq.fderiv_eq (𝕜 := ℝ))

theorem Envelope.mono (h : Envelope a r m n u) (he : ∀ z, ‖m z‖ ≤ ‖l z‖) :
    Envelope a r l n u := by
  induction n generalizing u with
  | zero =>
    obtain ⟨A, ha, hu⟩ := h.estimate
    exact ⟨⟨A, ha, fun y hy z hz hn =>
      (hu _ hy _ hz hn).trans (mul_le_mul_of_nonneg_left (he z) ha)⟩, h.smooth⟩
  | succ n ih => exact ⟨ih h.previous, fun b => ih (h.base b)⟩

theorem Envelope.add (hu : Envelope a r m n u) (hv : Envelope a r m n v) :
    Envelope a r m n (u + v) := by
  induction n generalizing u v with
  | zero =>
    obtain ⟨A, ha, hu'⟩ := hu.estimate
    obtain ⟨B, hb, hv'⟩ := hv.estimate
    refine ⟨⟨_, add_nonneg ha hb, ?_⟩, fun y hy z hz hn =>
      (hu.smooth _ hy _ hz hn).add (hv.smooth _ hy _ hz hn)⟩
    intro y hy z hz hn
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hu' _ hy _ hz hn) (hv' _ hy _ hz hn))
  | succ n ih =>
    refine ⟨ih hu.previous hv.previous, fun b => ?_⟩
    apply (ih (hu.base b) (hv.base b)).congr
    intro y hy z hz hn
    filter_upwards [hu.near hy hz hn, hv.near hy hz hn] with p h k
    simp only [baseDir, dir, fderiv_add h k, Pi.add_apply, _root_.add_apply]

theorem Envelope.mul (hu : Envelope a r m n u) (hv : Envelope a r l n v) :
    Envelope a r (m * l) n (u * v) := by
  induction n generalizing u v with
  | zero =>
    obtain ⟨A, ha, hu'⟩ := hu.estimate
    obtain ⟨B, hb, hv'⟩ := hv.estimate
    refine ⟨⟨_, mul_nonneg ha hb, ?_⟩, fun y hy z hz hn =>
      (hu.smooth _ hy _ hz hn).mul (hv.smooth _ hy _ hz hn)⟩
    intro y hy z hz hn
    rw [Pi.mul_apply, Pi.mul_apply, norm_mul, norm_mul, mul_mul_mul_comm A]
    exact mul_le_mul (hu' _ hy _ hz hn) (hv' _ hy _ hz hn) (norm_nonneg _)
      (mul_nonneg ha (norm_nonneg _))
  | succ n ih =>
    refine ⟨ih hu.previous hv.previous, fun b => ?_⟩
    apply ((ih (hu.base b) hv.previous).add (ih hu.previous (hv.base b))).congr
    intro y hy z hz hn
    filter_upwards [hu.near hy hz hn, hv.near hy hz hn] with p h k
    simp [baseDir, dir, (h.hasFDerivAt.mul k.hasFDerivAt).fderiv, mul_comm, add_comm]

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
