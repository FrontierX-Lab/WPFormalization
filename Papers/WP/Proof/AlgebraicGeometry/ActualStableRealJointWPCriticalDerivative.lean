import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNGoods
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableCenter

/-! The cuff Jacobian detects the regular locus without any rank assumption. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}


open SmoothCurves

theorem cuff_rank (h : ContDiffAt ℝ 1 (coords F ∘ m) x)
    (α : Alt d₀ 2) (hα : ∀ v w, α ![v, w] = cuffPairing F m x v w)
    (hpos : liouville α ≠ 0) :
    (fderiv ℝ (coords F ∘ m) x).det ≠ 0 := by
  let A := fderiv ℝ (coords F ∘ m) x
  let K : V →L[ℝ] V := ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (ordered d₀ ((interleave d₀).symm j))
  have h₁ (a : V) (k : Fin d₀) : K a (even k) = (split g n a).1 k := by
    change a (ordered d₀ ((interleave d₀).symm (interleave d₀ (.inl k)))) = _
    rw [Equiv.symm_apply_apply,split_length]
  have h₂ (a : V) (k : Fin d₀) : K a (odd k) = (split g n a).2 k := by
    change a (ordered d₀ ((interleave d₀).symm (interleave d₀ (.inr k)))) = _
    rw [Equiv.symm_apply_apply,split_twist]
  have he : ((standard d₀).compContinuousLinearMap K).compContinuousLinearMap A = α := by
    ext v
    let a := v 0
    let b := v 1
    rw [show v = ![a,b] by funext j; fin_cases j <;> rfl,hα]
    change standard d₀ (K ∘ A ∘ ![a,b]) = _
    rw [show K ∘ A ∘ ![a,b] = ![K (A a),K (A b)] by funext j; fin_cases j <;> rfl,
      standard_eval, cuffPairing]
    have hd := h.differentiableAt one_ne_zero
    simp only [h₁,h₂,A,cuff_derivative F m _ hd,angle_coordinate F h,mul_comm]
  rw [← he,liouville_pullback] at hpos
  exact left_ne_zero_of_mul hpos

theorem cuff_regular_of_rank (h : ContDiffAt ℝ 1 (coords F ∘ m) x)
    (α : Alt d₀ 2) (hα : ∀ v w, α ![v, w] = cuffPairing F m x v w)
    (hp : 0 ≤ liouville α) (hn : (fderiv ℝ (coords F ∘ m) x).det ≠ 0) :
    RegularAt g n (coords F ∘ m) α x := by
  let A := fderiv ℝ (coords F ∘ m) x
  let B := (LinearMap.equivOfDetNeZero A.toLinearMap hn).toContinuousLinearEquiv
  refine ⟨B,h.hasStrictFDerivAt one_ne_zero,⟨fun _ => 1,fun _ => one_mul _,?_⟩,hp⟩
  intro j u
  change α ![B.symm u,B.symm (twist j)] = _
  rw [hα, cuffPairing]
  have hd := h.differentiableAt one_ne_zero
  have hb (w : V) : fderiv ℝ (coords F ∘ m) x (B.symm w) = w := B.apply_symm_apply w
  simp only [cuff_derivative F m _ hd,angle_coordinate F h,hb,split_twist_left,
    split_twist_right,zero_mul,sub_zero,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,one_mul]

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
