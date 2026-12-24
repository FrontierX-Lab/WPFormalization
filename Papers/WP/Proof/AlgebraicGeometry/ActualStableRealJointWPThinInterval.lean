import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPhysical
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortRecover

/-! Measure the short interval at one cuff with all other lengths fixed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory

def intervalMass (g : ℕ) (i : Fin n) (L : Fin n → ℝ) (R : ℝ) :=
  ∫ x in (0 : ℝ)..R, x * (actualWPModuliMeasure g n (Function.update L i x) univ).toReal

def CapTest (hs : 2 < 2 * g + n) (i : Fin n) (L : Fin n → ℝ) : Prop :=
  ∀ᶠ R in 𝓝[>] (0 : ℝ), intervalMass g i L R =
    Drop.capVolume hs i L 0 - Drop.capVolume hs i L (R ^ 2 / 2)

theorem cap_mass (hs : 2 < 2 * g + n) (i : Fin n) (L : Fin n → ℝ) (R : ℝ) :
    Drop.capVolume hs i L 0 - Drop.capVolume hs i L (R ^ 2 / 2) =
      ∫ x in (0 : ℝ)..R, x * boundaryValue g n (Function.update L i x) := by
  rw [Drop.cap_length_integral,Drop.cap_zero,sub_sub_cancel]

theorem update_nonneg {L : Fin n → ℝ} (hL : ∀ j, 0 ≤ L j) (i : Fin n)
    {x : ℝ} (hx : 0 ≤ x) (j : Fin n) : 0 ≤ Function.update L i x j := by
  by_cases h : j = i
  · simpa only [h,Function.update_self] using hx
  rw [Function.update_of_ne h]
  exact hL j

theorem interval_eq (hs : 2 < 2 * g + n) (i : Fin n) (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j)
    (R : ℝ) (hR : 0 ≤ R) :
    intervalMass g i L R = ∫ x in (0 : ℝ)..R, x * (V) g n (Function.update L i x) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hR]
  intro x hx
  exact congrArg (x * ·) (Numerical.volume _ (Nat.zero_lt_of_lt i.isLt) hs _
    (update_nonneg hL i hx.1))

theorem analytic_axis (g : ℕ) (i : Fin n) (L : Fin n → ℝ) :
    AnalyticOnNhd ℝ (fun t => boundaryValue g n (Function.update L i t)) univ ∧
      AnalyticOnNhd ℝ (fun t => (V) g n (Function.update L i t)) univ := by
  have ha (x : ℝ) (j : Fin n) : AnalyticAt ℝ (fun t => Function.update L i t j) x := by
    by_cases hj : j = i
    · simp only [hj,Function.update_self]
      exact analyticAt_id
    · simp only [Function.update_of_ne hj]
      exact analyticAt_const
  exact ⟨fun x _ => (ShortExit.analytic_values g _ x (ha x)).1,
    fun x _ => (ShortExit.analytic_values g _ x (ha x)).2⟩

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
