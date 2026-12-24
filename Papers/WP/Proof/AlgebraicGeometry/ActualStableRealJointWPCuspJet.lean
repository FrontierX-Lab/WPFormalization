import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspLinear

/-! All base derivatives up to a fixed order on a common punctured polydisk. -/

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

def Jet (a : E) (s r : ℝ) : ℕ → (E × ℂ → ℝ) → Prop
  | 0, u => Regular a s r u ∧ Limited a s r u
  | n + 1, u => Jet a s r n u ∧ Varies a s r u ∧ ∀ b, Jet a s r n (baseDir b u)

variable {n : ℕ}

theorem Jet.previous (h : Jet a s r (n + 1) u) : Jet a s r n u := h.1

theorem Jet.varies (h : Jet a s r (n + 1) u) : Varies a s r u := h.2.1

theorem Jet.base (h : Jet a s r (n + 1) u) (b : E) : Jet a s r n (baseDir b u) := h.2.2 b

theorem Jet.regular (h : Jet a s r n u) : Regular a s r u := by
  induction n with
  | zero => exact h.1
  | succ n ih => exact ih h.previous

theorem Jet.limited (h : Jet a s r n u) : Limited a s r u := by
  induction n with
  | zero => exact h.2
  | succ n ih => exact ih h.previous

theorem Jet.congr (h : Jet a s r n u)
    (he : ∀ y ∈ closedBall a s, ∀ z ∈ D r, z ≠ 0 → u =ᶠ[𝓝 (y, z)] v) :
    Jet a s r n v := by
  induction n generalizing u v with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro y hy z hz hn
      filter_upwards [h.regular y hy z hz hn, (he _ hy _ hz hn).eventuallyEq_nhds] with p hp hq
      exact hp.congr_of_eventuallyEq hq.symm
    obtain ⟨A, ha, hu⟩ := h.limited
    refine ⟨A, ha, ?_⟩
    intro y hy z hz hn
    rw [← (he _ (ball_subset_closedBall hy) _ hz hn).self_of_nhds]
    exact hu _ hy _ hz hn
  | succ n ih =>
    refine ⟨ih h.previous he, ?_, fun b => ih (h.base b) ?_⟩
    · obtain ⟨A, ha, hu⟩ := h.varies
      refine ⟨A, ha, ?_⟩
      intro y hy w hw z hz hn
      rw [← (he _ (ball_subset_closedBall hy) _ hz hn).self_of_nhds,
        ← (he _ (ball_subset_closedBall hw) _ hz hn).self_of_nhds]
      exact hu _ hy _ hw _ hz hn
    intro y hy z hz hn
    exact (he _ hy _ hz hn).eventuallyEq_nhds.mono fun _ hq =>
      congrArg (fun f : (E × ℂ) →L[ℝ] ℝ => f (b, 0)) (hq.fderiv_eq (𝕜 := ℝ))

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
