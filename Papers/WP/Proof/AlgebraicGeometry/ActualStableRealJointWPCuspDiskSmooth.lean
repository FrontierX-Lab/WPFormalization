import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspDiskDerivative

/-! Smoothness and termwise differentiation for all lists of base directions. -/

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

def iteratedDirection : List E → (E → ℝ) → E → ℝ
  | [], f => f
  | b :: bs, f => iteratedDirection bs (dir b f)

theorem iterated_congr {F G : E → ℝ} (h : F =ᶠ[𝓝 a] G) (bs : List E) :
    iteratedDirection bs F =ᶠ[𝓝 a] iteratedDirection bs G := by
  induction bs generalizing F G with
  | nil => exact h
  | cons b bs ih =>
    apply ih (F := dir b F) (G := dir b G)
    exact h.eventuallyEq_nhds.mono fun _ hq =>
      congrArg (fun f : E →L[ℝ] ℝ => f b) (hq.fderiv_eq (𝕜 := ℝ))

variable [FiniteDimensional ℝ E]

theorem disk_iterated (h : ∀ n, Envelope a r m n u) (hi : IntegrableOn m (D r))
    (bs : List E) {y : E} (hy : y ∈ U) :
    iteratedDirection bs (diskPush r u) y = diskPush r (iteratedBase bs u) y := by
  induction bs generalizing u with
  | nil => rfl
  | cons b bs ih =>
    have he : dir b (diskPush r u) =ᶠ[𝓝 y] diskPush r (baseDir b u) :=
      (isOpen_ball.eventually_mem hy).mono fun _ hp => (h 1).directional hi hp b
    exact (iterated_congr he bs).self_of_nhds.trans
      (ih (u := baseDir b u) (fun n => (h (n + 1)).base b))

theorem disk_smooth (h : ∀ n, Envelope a r m n u) (hi : IntegrableOn m (D r)) :
    ContDiffOn ℝ ∞ (diskPush r u) U := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing u with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun _ hy => ((h 1).derivative hi hy).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun _ hy => ((h 1).derivative hi hy).differentiableAt.differentiableWithinAt,
      by simp, horizontal_smooth (fun b => ?_)⟩
    exact (ih (u := baseDir b u) (fun k => (h (k + 1)).base b)).congr
      (fun _ hy => (h 1).directional hi hy b)

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
