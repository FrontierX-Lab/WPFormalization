import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSingleFlux

/-! Sum the height-truncated flux discrepancies over all orders of the moment test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "W₂" => heightWeight (hr := hr)

theorem sum_single_flux_limit (H : Height (stable_succ hr))
    (hN : GoodPotential (stable_succ hr) K.N) (hb : K.HeightBound H)
    {N : ℕ} (hD : N < d₀) (ε : ℝ) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y => (W₂) H R (i₀ l) y *
      ∑ j ∈ Finset.range (N + 1), orderWeight j *
        (K.heightCapFlux j ε (iteratedDeriv (N - j) (rise s)) l y -
          iteratedDeriv (N - j) (rise s) (K.moment (i₀ l) y) * K.heightCapCoeff j ε l y)) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y *
      ∑ j ∈ Finset.range (N + 1), orderWeight j *
        (K.heightCapFlux j ε (iteratedDeriv (N - j) (rise s)) l y -
          iteratedDeriv (N - j) (rise s) (K.moment (i₀ l) y) * K.heightCapCoeff j ε l y))
      atTop (𝓝 0) := by
  let f (j : ℕ) (l : b₀) (y : V) :=
    K.heightCapFlux j ε (iteratedDeriv (N - j) (rise s)) l y -
      iteratedDeriv (N - j) (rise s) (K.moment (i₀ l) y) * K.heightCapCoeff j ε l y
  let F (R : ℝ) (j : Fin (N + 1)) (l : b₀) (y : V) := (W₂) H R (i₀ l) y * f j l y
  let w (j : Fin (N + 1)) := orderWeight j
  have h (j : Fin (N + 1)) := K.single_flux_limit H hN hb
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
