import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspJet

/-! Algebra of uniform estimates on one punctured parameter domain. -/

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

variable {n : ℕ}

theorem Jet.add (hu : Jet a s r n u) (hv : Jet a s r n v) : Jet a s r n (u + v) := by
  induction n generalizing u v with
  | zero =>
    refine ⟨?_, hu.limited.add hv.limited⟩
    intro y hy z hz hn
    filter_upwards [hu.regular y hy z hz hn, hv.regular y hy z hz hn] with p h k
    exact h.add k
  | succ n ih =>
    refine ⟨ih hu.previous hv.previous, hu.varies.add hv.varies, ?_⟩
    intro b
    apply (ih (hu.base b) (hv.base b)).congr
    intro y hy z hz hn
    filter_upwards [hu.regular y hy z hz hn, hv.regular y hy z hz hn] with p h k
    simp only [baseDir, dir, fderiv_add (h.differentiableAt (by simp))
      (k.differentiableAt (by simp)), Pi.add_apply, _root_.add_apply]

theorem Jet.mul (hu : Jet a s r n u) (hv : Jet a s r n v) : Jet a s r n (u * v) := by
  induction n generalizing u v with
  | zero =>
    refine ⟨?_, hu.limited.mul hv.limited⟩
    intro y hy z hz hn
    filter_upwards [hu.regular y hy z hz hn, hv.regular y hy z hz hn] with p h k
    exact h.mul k
  | succ n ih =>
    refine ⟨ih hu.previous hv.previous, hu.varies.mul hv.varies hu.limited hv.limited, ?_⟩
    intro b
    apply ((ih (hu.base b) hv.previous).add (ih hu.previous (hv.base b))).congr
    intro y hy z hz hn
    filter_upwards [hu.regular y hy z hz hn, hv.regular y hy z hz hn] with p h k
    have h' := (h.differentiableAt (by simp)).hasFDerivAt
    have k' := (k.differentiableAt (by simp)).hasFDerivAt
    simp [baseDir, dir, (h'.mul k').fderiv, mul_comm, add_comm]

theorem jet_zero (a : E) (s r : ℝ) (n : ℕ) : Jet a s r n 0 := by
  induction n with
  | zero =>
    exact ⟨fun _ _ _ _ _ => Eventually.of_forall fun _ => contDiffAt_const,
      0, le_rfl, fun _ _ _ _ _ => (norm_zero : ‖(0 : ℝ)‖ = 0).le⟩
  | succ n ih =>
    refine ⟨ih, ⟨0, le_rfl, ?_⟩, ?_⟩
    · intro y hy w hw z hz hn
      simp
    intro b
    have he : baseDir b (0 : E × ℂ → ℝ) = 0 := by
      funext p
      simp [baseDir, dir]
    rw [he]
    exact ih

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
