import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularNear

/-! Compact annuli give a common cutoff bound as the centre moves over the base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

open Forget.Fibre.Division
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : E × ℂ → ℝ} {c d : E × ℂ → ℂ} {x y : E} {z : ℂ}
    {w f : ℂ → ℝ} {φ : ℝ → ℝ} {P S R B : ℝ} {q : E → ℂ}

variable {a b : E × ℂ → ℂ} {positive : Bool}

def Divided (positive : Bool) (a b c d : E × ℂ → ℂ) (q : E → ℂ) (y : E) (R : ℝ) : Prop :=
  ∀ z ∈ closedBall (0 : ℂ) R, if positive then
    a (y, z) = (z - q y) * c (y, z) ∧ b (y, z) = d (y, z)
    else a (y, z) = c (y, z) ∧ b (y, z) = (z - q y) * d (y, z)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem Divided.off (h : Divided positive a b c d q y R)
    (hz : z ∈ closedBall (0 : ℂ) R) (hn : c (y, z) ≠ 0) (ht : d (y, z) ≠ 0)
    (hq : z - q y ≠ 0) :
    a (y, z) ≠ 0 ∧ b (y, z) ≠ 0 ∧ a (y, z) / b (y, z) =
      factored positive (q y) (fun t => c (y, t)) (fun t => d (y, t)) z := by
  have hh := h z hz
  cases positive <;> simp only [Bool.false_eq_true,↓reduceIte] at hh
  · rw [hh.1,hh.2]
    exact ⟨hn,mul_ne_zero hq ht,rfl⟩
  rw [hh.1,hh.2]
  exact ⟨mul_ne_zero hq hn,ht,rfl⟩

omit [NormedSpace ℂ E] in
theorem annulus_bound (hp : 0 < P) (hq : ContinuousAt q x) (hx : q x = 0)
    (u : E × ℂ → ℝ) (hu : ∀ z ∈ closedBall (0 : ℂ) R, z ≠ 0 → ContinuousAt u (x, z)) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ∀ z ∈ ball (0 : ℂ) R, P < ‖z - q y‖ →
      ∀ᶠ l in 𝓝 z, ‖u (y, l)‖ ≤ B := by
  let K := closedBall (0 : ℂ) R \ ball 0 (P / 2)
  have hk : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hn (z) (hz : z ∈ K) : z ≠ 0 := by
    rintro rfl
    exact hz.2 (mem_ball_self (half_pos hp))
  obtain ⟨B,hB⟩ := germ_bound hk u (fun z hz => hu z hz.1 (hn z hz))
  refine ⟨B,?_⟩
  have ht := hq.tendsto
  rw [hx] at ht
  filter_upwards [hB,ht.eventually (isOpen_ball.eventually_mem (mem_ball_self (half_pos hp)))]
    with y hy hh z hz hz'
  refine hy z ⟨ball_subset_closedBall hz,?_⟩
  intro hl
  rw [mem_ball,dist_zero_right] at hl hh
  linarith [norm_sub_le z (q y)]

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
