import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFluxLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstRise

/-! The weighted moment balance for a finite Taylor sum of any admissible degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)


local notation "W₂" => heightWeight (hr := hr)


theorem cross_rise_profile {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4) (r : ℕ) :
    ∃ C c : ℝ, (∀ z, z ≤ s / 2 → iteratedDeriv r (rise s) z = 0) ∧
      (∀ z, ‖iteratedDeriv r (rise s) z‖ ≤ C) ∧
      ∀ z, a / 4 ≤ z → iteratedDeriv r (rise s) z = c := by
  cases r with
  | zero =>
    rw [iteratedDeriv_zero]
    refine ⟨1, 1, fun _ h => rise_left hs (h.trans (half_le_self hs.le)), ?_,
      fun _ h => rise_right hs (by linarith)⟩
    intro z
    rw [rise, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  | succ r =>
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := s / 2) (b := 3 * s)).exists_bound_of_continuousOn
      (order_rise_smooth s (r + 1)).continuous.continuousOn
    refine ⟨|C|, 0, fun _ h => order_rise_off hs (fun hz => h.not_gt hz.1) r, ?_,
      fun _ h => order_rise_off hs (fun hz => (hu.trans h).not_gt hz.2) r⟩
    intro z
    by_cases hz : z ∈ Set.Ioo (s / 2) (3 * s)
    · exact (hC z ⟨hz.1.le, hz.2.le⟩).trans (le_abs_self _)
    rw [order_rise_off hs hz r, norm_zero]
    exact abs_nonneg _


def crossRise {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4) (r : ℕ) : CrossWeight hr where
  value i := iteratedDeriv r (rise s) ∘ K.moment i
  smooth i y hy := by
    obtain ⟨_,_,_,_,hc⟩ := cross_rise_profile hs hu r
    exact (K.cap_profile (order_rise_smooth s r) hc i hy).1
  invariant e y hy hi := congrArg _ (K.moment_change e y hy hi)
  bounded := by
    obtain ⟨C,_,_,hm,_⟩ := cross_rise_profile hs hu r
    exact ⟨C,fun _ _ _ => hm _⟩

theorem cross_rise_deriv {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4) (r : ℕ)
    (i : J₀) {y : V} (hy : y ∈ interior hr i) :
    fderiv ℝ ((K.crossRise hs hu r).value i) y =
      iteratedDeriv (r + 1) (rise s) (K.moment i y) • fderiv ℝ (K.moment i) y := by
  obtain ⟨_,_,_,_,hc⟩ := cross_rise_profile hs hu r
  rw [iteratedDeriv_succ]
  exact (K.cap_profile (order_rise_smooth s r) hc i hy).2

theorem cross_rise_limit (G : CrossWeight hr) (H : Height hr₁)
    (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    {j : ℕ} (hj : j < d₀) (ε : ℝ) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4) (r : ℕ) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y =>
      (W₂) H R (i₀ l) y * K.crossFluxTerm G j ε (iteratedDeriv r (rise s)) l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y *
      K.crossFluxTerm G j ε (iteratedDeriv r (rise s)) l y) atTop (𝓝 0) := by
  obtain ⟨_,_,hz,hm,hc⟩ := cross_rise_profile hs hu r
  exact K.cross_flux_limit G H hN hb hj ε (order_rise_smooth s r) (half_pos hs) hz hm hc

theorem sum_cross_flux_limit (G : CrossWeight hr) (H : Height hr₁)
    (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H)
    {N : ℕ} (hD : N < d₀) (ε : ℝ) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y => (W₂) H R (i₀ l) y *
      ∑ j ∈ Finset.range (N + 1), orderWeight j *
        K.crossFluxTerm G j ε (iteratedDeriv (N - j) (rise s)) l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y *
      ∑ j ∈ Finset.range (N + 1), orderWeight j *
        K.crossFluxTerm G j ε (iteratedDeriv (N - j) (rise s)) l y)
      atTop (𝓝 0) := by
  let f (j : ℕ) (l : b₀) (y : V) :=
    K.crossFluxTerm G j ε (iteratedDeriv (N - j) (rise s)) l y
  let F (R : ℝ) (j : Fin (N + 1)) (l : b₀) (y : V) := (W₂) H R (i₀ l) y * f j l y
  let w (j : Fin (N + 1)) := orderWeight j
  have h (j : Fin (N + 1)) := K.cross_rise_limit G H hN hb
    (lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hD) ε hs hu (N - j)
  have hi : ∀ᶠ R in atTop, ∀ j l, Integrable (F R j l) :=
    eventually_all.mpr fun j => (h j).1
  have ht := tendsto_finsetSum Finset.univ fun j _ => (h j).2.const_mul (w j)
  simp only [mul_zero, Finset.sum_const_zero] at ht
  have he (R : ℝ) (l : b₀) (y : V) :
      (W₂) H R (i₀ l) y * (∑ j ∈ Finset.range (N + 1), orderWeight j * f j l y) =
        ∑ j, w j * F R j l y := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => orderWeight j * f j l y), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  dsimp only [f] at he
  simp_rw [he]
  refine ⟨hi.mono fun R hR => (finite_average w (F R) hR).1, ht.congr' ?_⟩
  exact hi.mono fun R hR => (finite_average w (F R) hR).2.symm

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
