import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

noncomputable section
open Metric Set
open scoped Topology Pointwise

namespace WP.Topology.MovePuncture

lemma shiftedBall_mem_nhds (q : ℂ) (hq : ‖q‖ < 1) : ball (-q) 1 ∈ 𝓝 (0 : ℂ) := by
  apply isOpen_ball.mem_nhds
  simpa [mem_ball, dist_eq_norm] using hq

def shiftedBallGauge (q : ℂ) (hq : ‖q‖ < 1) : ℂ ≃ₜ ℂ :=
  gaugeRescaleHomeomorph (ball (-q) 1) (ball 0 1)
    (convex_ball _ _) (shiftedBall_mem_nhds q hq)
    (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_ball)
    (convex_ball _ _) (isOpen_ball.mem_nhds (by simp))
    (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_ball)

def movePuncture (q : ℂ) (hq : ‖q‖ < 1) : ℂ ≃ₜ ℂ :=
  (Homeomorph.addLeft (-q)).trans (shiftedBallGauge q hq)

@[simp] theorem movePuncture_self (q : ℂ) (hq : ‖q‖ < 1) : movePuncture q hq q = 0 := by
  change gaugeRescale (ball (-q) 1) (ball 0 1) (-q + q) = 0
  simp

lemma translated_ball (q : ℂ) :
    (Homeomorph.addLeft (-q)) '' ball (0 : ℂ) 1 = ball (-q) 1 := by
  change (-q +ᵥ ball (0 : ℂ) 1) = _
  simp only [vadd_ball, vadd_eq_add, add_zero]

lemma movePuncture_image_ball (q : ℂ) (hq : ‖q‖ < 1) :
    movePuncture q hq '' ball (0 : ℂ) 1 = ball 0 1 := by
  calc
    movePuncture q hq '' ball 0 1 =
        shiftedBallGauge q hq '' ((Homeomorph.addLeft (-q)) '' ball (0 : ℂ) 1) := by
      simp only [image_image]
      rfl
    _ = shiftedBallGauge q hq '' ball (-q) 1 := by rw [translated_ball]
    _ = ball 0 1 := by
      simpa only [shiftedBallGauge, isOpen_ball.interior_eq] using
        image_gaugeRescaleHomeomorph_interior
          (convex_ball (-q) 1) (shiftedBall_mem_nhds q hq)
          (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_ball)
          (convex_ball (0 : ℂ) 1) (isOpen_ball.mem_nhds (by simp))
          (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_ball)

lemma movePuncture_image_closedBall (q : ℂ) (hq : ‖q‖ < 1) :
    movePuncture q hq '' closedBall (0 : ℂ) 1 = closedBall 0 1 := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball (0 : ℂ) (by norm_num)
  rw [← hcl, (movePuncture q hq).image_closure, movePuncture_image_ball]

lemma movePuncture_image_sphere (q : ℂ) (hq : ‖q‖ < 1) :
    movePuncture q hq '' sphere (0 : ℂ) 1 = sphere 0 1 := by
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball (0 : ℂ) (by norm_num)
  rw [← hfr, (movePuncture q hq).image_frontier, movePuncture_image_ball]

lemma mem_iff_of_image_eq (e : ℂ ≃ₜ ℂ) (s : Set ℂ) (h : e '' s = s) (x : ℂ) :
    e x ∈ s ↔ x ∈ s := by
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := h.symm ▸ hx
    simpa [e.injective he] using hy
  · intro hx
    rw [← h]
    exact ⟨x, hx, rfl⟩

lemma movePuncture_norm_lt_iff (q : ℂ) (hq : ‖q‖ < 1) (x : ℂ) :
    ‖movePuncture q hq x‖ < 1 ↔ ‖x‖ < 1 := by
  simpa only [mem_ball, dist_zero_right] using
    mem_iff_of_image_eq (movePuncture q hq) _ (movePuncture_image_ball q hq) x

lemma movePuncture_norm_le_iff (q : ℂ) (hq : ‖q‖ < 1) (x : ℂ) :
    ‖movePuncture q hq x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  simpa only [mem_closedBall, dist_zero_right] using
    mem_iff_of_image_eq (movePuncture q hq) _ (movePuncture_image_closedBall q hq) x

def sphereHomeomorph (q : ℂ) (hq : ‖q‖ < 1) :
    sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
  (movePuncture q hq).subtype fun x =>
    (mem_iff_of_image_eq (movePuncture q hq) _ (movePuncture_image_sphere q hq) x).symm

def puncturedHomeomorph (q : ℂ) (hq : ‖q‖ < 1) :
    {z : ℂ // ‖z‖ ≤ 1 ∧ z ≠ q} ≃ₜ {z : ℂ // ‖z‖ ≤ 1 ∧ z ≠ 0} :=
  (movePuncture q hq).subtype fun x => by
    rw [movePuncture_norm_le_iff]
    refine and_congr Iff.rfl (not_congr ?_)
    constructor
    · intro hx
      subst x
      exact movePuncture_self q hq
    · intro hx
      exact (movePuncture q hq).injective (hx.trans (movePuncture_self q hq).symm)

@[simp] theorem sphereHomeomorph_coe (q : ℂ) (hq : ‖q‖ < 1) (z : sphere (0 : ℂ) 1) :
    (sphereHomeomorph q hq z).val = movePuncture q hq z.val := rfl

@[simp] theorem puncturedHomeomorph_symm_coe (q : ℂ) (hq : ‖q‖ < 1)
    (z : {z : ℂ // ‖z‖ ≤ 1 ∧ z ≠ 0}) :
    ((puncturedHomeomorph q hq).symm z).val = (movePuncture q hq).symm z.val := rfl

end WP.Topology.MovePuncture
