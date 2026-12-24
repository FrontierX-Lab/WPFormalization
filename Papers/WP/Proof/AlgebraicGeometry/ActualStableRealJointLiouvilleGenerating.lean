import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleDouble

/-! The real slice of a holomorphic primitive gives a scalar potential and the Liouville form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Liouville



local notation "U₀" => complexAtlas hr
local notation "R₀" => comparisons hr
local notation "c₀" => complexify (WP.dimension g n)


variable {hr} {L : Fin n → ℝ} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}

local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)


local notation "Z" => Model (WP.dimension g n) × Model (WP.dimension g n)
local notation "I₀" => Fin (WP.dimension g n)
local notation "Δ" => diagonalMap (WP.dimension g n)
variable {A : (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {T : Fin (WP.dimension g n) → (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {l : Fin (WP.dimension g n) → RealModel (WP.dimension g n) → ℝ}


def Generated (f : V → ℝ) (l : I₀ → V → ℝ) (T : I₀ → Z → ℂ)
    (A : Z → ℂ) (x : V) : Prop :=
  ∀ᶠ z in 𝓝 x, ContDiffAt ℂ ∞ A (Δ z) ∧
    (∀ j, ContDiffAt ℂ ∞ (T j) (Δ z) ∧ imagPart (T j) z = 0) ∧
    (∀ v, firstPart A z v = ∑ j, (l j z : ℂ) * firstPart (T j) z v) ∧
    f z = 4 * π * imagPart A z

theorem generated_smooth {f : V → ℝ} (h : Generated f l T A x) : ContDiffAt ℝ ∞ f x := by
  have ht := (parts_smooth h.self_of_nhds.1).2
  exact (contDiffAt_const.mul ht).congr_of_eventuallyEq (h.mono fun _ hz => hz.2.2.2)

def actionForm (l t : I₀ → V → ℝ) (f : V → ℝ) (u x : V) :=
  (∑ j, l j x * dir u (t j) x) - dir u f x

theorem generated_form (h : Generated (N.value i) l T A x) (u : V) :
    N.slope i x u = actionForm l (realPart ∘ T) (realPart A) u x := by
  have h₀ := h.self_of_nhds
  have h₁ := diagonal_first (h₀.1.differentiableAt (by simp)) u
  have h₂ (j) : dir u (realPart (T j)) x = 2 * (firstPart (T j) x u).re :=
    diagonal_real ((h₀.2.1 j).1.differentiableAt (by simp)) (h.mono fun _ hz => (hz.2.1 j).2) u
  have h₃ : N.slope i x u = dir (J₀ u) (imagPart A) x := by
    have hs := ((parts_smooth h₀.1).2.differentiableAt (by simp)).hasFDerivAt
    have hd := (hs.const_mul (4 * π)).congr_of_eventuallyEq
      (show N.value i =ᶠ[𝓝 x] (fun z => 4 * π * imagPart A z) from h.mono fun _ hz => hz.2.2.2)
    rw [Scalar.slope,hd.fderiv]
    change (4 * π)⁻¹ * (4 * π * dir (J₀ u) (imagPart A) x) = _
    exact inv_mul_cancel_left₀ (by positivity) _
  have hh : (∑ j, l j x * dir u (realPart (T j)) x) = 2 * (firstPart A x u).re := by
    rw [h₀.2.2.1,Complex.re_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [h₂,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  rw [h₃,actionForm]
  simp only [Function.comp_apply]
  linarith only [h₁,hh]

theorem generated_germ (h : Generated (N.value i) l T A x) (u : V) :
    (fun z => N.slope i z u) =ᶠ[𝓝 x] actionForm l (realPart ∘ T) (realPart A) u := by
  filter_upwards [eventually_eventually_nhds.mpr h] with z hz
  exact generated_form hz u


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
