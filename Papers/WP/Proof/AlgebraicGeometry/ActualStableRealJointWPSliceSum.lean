import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceRegular

/-! Local Hessians of a finite sum of smooth pushforwards. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set MeasureTheory
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Slice
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : E} {f w : E × ℂ → ℝ}

open Relative

variable {u v : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem hessian_add (J : E → E) (hu : ContDiffAt ℝ ∞ u a) (hv : ContDiffAt ℝ ∞ v a)
    (b c : E) :
    hessian J (u + v) b c a = hessian J u b c a + hessian J v b c a := by
  have hh (s t : E) : dir s (dir t (u + v)) a =
      dir s (dir t u) a + dir s (dir t v) a := by
    have he : dir t (u + v) =ᶠ[𝓝 a] dir t u + dir t v := by
      filter_upwards [((hu.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)),
        ((hv.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp))] with y h k
      unfold dir
      rw [fderiv_add (h.differentiableAt one_ne_zero) (k.differentiableAt one_ne_zero)]
      rfl
    have hd {g : E → ℝ} (h : ContDiffAt ℝ ∞ g a) : DifferentiableAt ℝ (dir t g) a :=
      ((h.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := t))).differentiableAt (by simp)
    change fderiv ℝ (dir t (u + v)) a s = _
    rw [he.fderiv_eq, fderiv_add (hd hu) (hd hv)]
    rfl
  rw [hessian, hessian, hessian, hh, hh]
  ring

omit [FiniteDimensional ℝ E] in
theorem hessian_sum_at {ι : Type} (J : E → E) (g : ι → E → ℝ)
    (h : ∀ i, ContDiffAt ℝ ∞ (g i) a) (b c : E) (s : Finset ι) :
    hessian J (∑ i ∈ s, g i) b c a = ∑ i ∈ s, hessian J (g i) b c a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz (t : E) : dir t (0 : E → ℝ) = 0 := by
      funext y
      change fderiv ℝ (fun _ : E => (0 : ℝ)) y t = 0
      simp
    simp only [Finset.sum_empty, hessian, hz, sub_self, mul_zero]
  | @insert i s hi ih =>
    have hs : ContDiffAt ℝ ∞ (∑ k ∈ s, g k) a := by
      rw [show (∑ k ∈ s, g k) = fun x => ∑ k ∈ s, g k x by ext; simp]
      exact ContDiffAt.sum fun k _ => h k
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hessian_add J (h i) hs, ih]

end Slice
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
