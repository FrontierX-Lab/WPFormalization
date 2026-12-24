import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspGradientControl

/-! Bounds for horizontal and mixed components of the singular Hessian. -/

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


open MeasureTheory Boundary
open scoped Real
open Plane

variable {w : ℂ → ℝ} {z : ℂ}


variable [FiniteDimensional ℝ E]
variable {t l : E × ℂ → ℝ} (J : E →L[ℝ] E)
local notation "JJ" => prodJ J
local notation "hH" i:max j:max z:max => hessian (JJ) u (hor i) (hor j) (a,z)
local notation "hV" i:max j:max z:max => hessian (JJ) u (hor i) (ver E j) (a,z)
local notation "C" => ball a r


theorem horizontal_levi (hr : 0 < r) (hu : Regular a r r u)
    (hc : ∀ y ∈ C, CompleteDisk r (fun z => u (y, z))) (b c : E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ D r, z ≠ 0 → ‖hH b c z‖ ≤ M := by
  have hp (i : E) : JJ (hor i) = hor (J i) := Prod.ext rfl (mul_zero _)
  obtain ⟨M, hm, h⟩ := ((all_base_jets hr hu hc 1 (J c)).base b).limited
  obtain ⟨N, hn, h'⟩ := ((all_base_jets hr hu hc 1 (J b)).base c).limited
  refine ⟨‖(4 * π)⁻¹‖ * (M + N), by positivity, ?_⟩
  intro z hz hne
  rw [hessian, hp, hp, norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (h a (mem_ball_self hr) z hz hne) (h' a (mem_ball_self hr) z hz hne)))
    (norm_nonneg _)

theorem mixed_levi (hr : 0 < r) (hu : Regular a r r u)
    (hc : ∀ y ∈ C, CompleteDisk r (fun z => u (y, z))) (b : E) (d : ℂ) :
    ∃ s > 0, IntegrableOn (fun z => (hV b d z)^2) (ball (0 : ℂ) s) := by
  have hp : JJ (hor b) = hor (J b) := Prod.ext rfl (mul_zero _)
  have hd : JJ (ver E d) = ver E (Complex.I * d) := Prod.ext (map_zero J) rfl
  obtain ⟨s, hs, he⟩ := base_energy hr hu hc b
  obtain ⟨t, ht, hj⟩ := base_energy hr hu hc (J b)
  let F := fun z => dir (ver E (Complex.I * d)) (baseDir b u) (a,z)
  let G := fun z => dir (ver E d) (baseDir (J b) u) (a,z)
  have ha : ∃ l > 0, IntegrableOn (fun z => F z ^ 2 + G z ^ 2) (ball (0 : ℂ) l) :=
    add_mass ⟨s, hs, he _⟩ ⟨t, ht, hj _⟩
  obtain ⟨l, hl, ha⟩ := ha
  refine dominated_mass (g := fun z => ((4 * π)⁻¹ ^ 2 * 2) * (F z ^ 2 + G z ^ 2))
    ⟨l, hl, ha.const_mul _⟩ ?_
  filter_upwards [closedBall_mem_nhds (0 : ℂ) hr] with z hz hn
  have hh := (hu _ (mem_closedBall_self hr.le) _ hz hn).self_of_nhds
  have hs' (i j) := (smooth_direction (smooth_direction hh i) j).continuousAt
  refine ⟨?_, ?_⟩
  · have hw : ContinuousAt (hessian JJ u (hor b) (ver E d)) (a,z) :=
      continuousAt_const.mul ((hs' _ _).sub (hs' _ _))
    exact (hw.comp (f := fun w => (a,w)) (continuousAt_const.prodMk continuousAt_id)).pow 2
  rw [Real.norm_of_nonneg (sq_nonneg _), hessian, hp, hd, commute_direction hh (hor b),
    mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change (F z - G z)^2 ≤ _
  nlinarith [sq_nonneg (F z + G z)]

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
