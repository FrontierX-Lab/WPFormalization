import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyTerm

/-! Sum the weighted Stokes identities at a common scale. -/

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

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a) (E : FixedClosed hr)

local notation "W₂" => heightWeight (hr := hr)

variable (H : Height (stable_succ hr))

theorem many_sum_height (q : ℕ) (f : ℕ → b₀ → V → ℝ)
    (hf : ∀ j ≤ q, (∀ᶠ R in atTop, ∀ l, Integrable fun y => (W₂) H R (i₀ l) y * f j l y) ∧
      Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y * f j l y) atTop (𝓝 0)) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y => (W₂) H R (i₀ l) y *
      ∑ j ∈ Finset.range (q + 1), orderWeight j * f j l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y *
      ∑ j ∈ Finset.range (q + 1), orderWeight j * f j l y) atTop (𝓝 0) := by
  let F (R : ℝ) (j : Fin (q + 1)) (l : b₀) (y : V) := (W₂) H R (i₀ l) y * f j l y
  let w (j : Fin (q + 1)) := orderWeight j
  have h (j : Fin (q + 1)) := hf j (Nat.le_of_lt_succ j.isLt)
  have hi : ∀ᶠ R in atTop, ∀ j l, Integrable (F R j l) :=
    eventually_all.mpr fun j => (h j).1
  have ht := tendsto_finsetSum Finset.univ fun j _ => (h j).2.const_mul (w j)
  simp only [mul_zero, Finset.sum_const_zero] at ht
  have he (R : ℝ) (l : b₀) (y : V) :
      (W₂) H R (i₀ l) y * (∑ j ∈ Finset.range (q + 1), orderWeight j * f j l y) =
        ∑ j, w j * F R j l y := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => orderWeight j * f j l y), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp_rw [he]
  refine ⟨hi.mono fun R hR => (finite_average w (F R) hR).1, ht.congr' ?_⟩
  exact hi.mono fun R hR => (finite_average w (F R) hR).2.symm

def manyTotal (G : CrossWeight hr) (q : ℕ) (ε s : ℝ) (l : b₀) (y : V) :=
  ∑ j ∈ Finset.range (q + 1), orderWeight j *
    K.manyTerm E G j ε (iteratedDeriv (q - j) (rise s)) l y

theorem many_total_limit (G : CrossWeight hr) (hE : E.ChartBounded)
    (hN : GoodPotential hr₁ K.N) (hb : K.HeightBound H) (q : ℕ) (hd : q < d₀)
    (ε : ℝ) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y =>
      (W₂) H R (i₀ l) y * K.manyTotal E G q ε s l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y * K.manyTotal E G q ε s l y)
      atTop (𝓝 0) := by
  apply many_sum_height H q (fun j => K.manyTerm E G j ε (iteratedDeriv (q - j) (rise s)))
  intro j hj
  obtain ⟨_,_,hz,hm,hc⟩ := cross_rise_profile hs hu (q - j)
  exact K.many_term_limit E G H hE hN hb (lt_of_le_of_lt hj hd) ε
    (order_rise_smooth s (q - j)) (half_pos hs) hz hm hc

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
