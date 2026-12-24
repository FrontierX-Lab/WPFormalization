import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleNormalize
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleAverage

/-! A continuous equivariant unit representative from the averaged mode. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery


def projected {Y : Type} (g : Y → ℂ) (b : Y → ℝ → Y) (y : Y) :=
  normalized (firstMode (g ∘ b y))

theorem projected_unit {Y : Type} (g : Y → ℂ) (b : Y → ℝ → Y) (y : Y)
    {z : ℂ} (hz : ‖z‖ = 1) (hc : Continuous (g ∘ b y)) {k : ℕ} (hk : 0 < k)
    (hp : Periodic (b y) (k : ℝ)) (hd : ∀ a, ‖g (b y a) - z * wave a‖ ≤ 1 / 4) :
    firstMode (g ∘ b y) ≠ 0 ∧ ‖projected g b y‖ = 1 ∧ ‖projected g b y - z‖ ≤ 1 / 2 :=
  near_unit hz (firstMode_dist hc hk (fun a => congrArg g (hp a)) hd)

theorem projected_turn {Y : Type} (g : Y → ℂ) (b : Y → ℝ → Y) (y : Y)
    (hc : Continuous (g ∘ b y)) {k : ℕ} (hk : 0 < k)
    (hp : Periodic (b y) (k : ℝ)) (t : ℝ)
    (ht : ∀ s, b (b y t) s = b y (s + t)) :
    projected g b (b y t) = projected g b y * wave t := by
  have he : g ∘ b (b y t) = fun s => (g ∘ b y) (s + t) := funext fun s => congrArg g (ht s)
  rw [projected,projected,he,firstMode_shift hc hk (fun a => congrArg g (hp a)),normalize_turn]

theorem projected_continuous {Y : Type} [TopologicalSpace Y] (g : Y → ℂ) (b : Y → ℝ → Y)
    {y : Y} (hn : firstMode (g ∘ b y) ≠ 0) {k : ℕ} (hk : 0 < k)
    (hp : ∀ᶠ u in 𝓝 y, Periodic (b u) (k : ℝ) ∧
      ∀ t, ContinuousAt (fun w : Y × ℝ => g (b w.1 w.2)) (u,t)) :
    ContinuousAt (projected g b) y := by
  obtain ⟨U,hu,ho,hy⟩ := _root_.mem_nhds_iff.mp hp
  let F := fun w : Y × ℝ => demod (g ∘ b w.1) w.2
  have hc : ContinuousOn (fun u => ∫ s in (0 : ℝ)..(k : ℝ), F (u,s)) U := by
    refine integral_continuousOn (by positivity) (fun u h t _ => ?_)
    exact ((hu h).2 t).div (wave_regular.continuous.continuousAt.comp continuous_snd.continuousAt)
      (wave_ne t)
  have hf : ContinuousAt (fun u => firstMode (g ∘ b u)) y := by
    apply ((hc.continuousAt (ho.mem_nhds hy)).div_const ((k:ℝ):ℂ)).congr_of_eventuallyEq
    filter_upwards [hp] with u h
    have he : Continuous (g ∘ b u) := continuous_iff_continuousAt.mpr fun t =>
      (h.2 t).comp (f := fun s : ℝ => (u,s)) (by fun_prop)
    exact firstMode_eq he hk (fun a => congrArg g (h.1 a))
  exact (normalize_regular hn).continuousAt.comp (f := fun u => firstMode (g ∘ b u)) hf

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
