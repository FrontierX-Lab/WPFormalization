import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleClosed

/-! Real trace potentials and the exterior derivative of the transgression form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped Matrix.Norms.Elementwise
namespace Holonomy.Goldman
namespace Periods


def dot : Mat →L[ℝ] Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => LinearMap.toContinuousLinearMap
        { toFun := trace A
          map_add' := trace_add A
          map_smul' := fun t B => trace_smul t A B }
      map_add' := fun A B => by
        ext C
        change trace (A+B) C = trace A C + trace B C
        rw [trace_comm,trace_add,trace_comm C A,trace_comm C B]
      map_smul' := fun t A => by
        ext C
        change trace (t • A) C = t * trace A C
        rw [trace_comm,trace_smul,trace_comm C A] }

abbrev Square := ℝ × ℝ
def e : Square := (1,0)
def j : Square := (0,1)

def part (F : Square → Mat) (v x : Square) := fderiv ℝ F x v

def potential (F G : Square → Mat) (v x : Square) := trace (F x) (part G v x)

def flux (F G : Square → Mat) (x : Square) :=
  trace (part F e x) (part G j x) - trace (part F j x) (part G e x)

variable {F G : Square → Mat}

theorem part_smooth (h : ContDiff ℝ ∞ F) (v : Square) : ContDiff ℝ ∞ (part F v) :=
  (h.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiff_const

theorem potential_smooth (h : ContDiff ℝ ∞ F) (k : ContDiff ℝ ∞ G) (v : Square) :
    ContDiff ℝ ∞ (potential F G v) :=
  (dot.contDiff.comp h).clm_apply (part_smooth k _)

theorem flux_continuous (h : ContDiff ℝ ∞ F) (k : ContDiff ℝ ∞ G) :
    Continuous (flux F G) := by
  have hd (a b : Square) : Continuous (fun x => trace (part F a x) (part G b x)) :=
    (dot.continuous.comp (part_smooth h a).continuous).clm_apply (part_smooth k b).continuous
  exact (hd _ _).sub (hd _ _)

theorem twice (h : ContDiff ℝ ∞ F) (a b x : Square) :
    part (part F b) a x = fderiv ℝ (fderiv ℝ F) x a b := by
  have ht := (h.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).differentiable (by simp) x
  have hd := (ContinuousLinearMap.apply ℝ Mat b).hasFDerivAt.comp x ht.hasFDerivAt
  exact congrArg (fun L : Square →L[ℝ] Mat => L a) hd.fderiv

theorem potential_deriv (h : ContDiff ℝ ∞ F) (k : ContDiff ℝ ∞ G) (u v x : Square) :
    fderiv ℝ (potential F G v) x u = trace (F x) (part (part G v) u x) +
      trace (part F u x) (part G v x) := by
  have ht := dot.hasFDerivAt.comp x ((h.differentiable (by simp) x).hasFDerivAt)
  have hv := ((part_smooth k v).differentiable (by simp) x).hasFDerivAt
  exact congrArg (fun L : Square →L[ℝ] ℝ => L u) (ht.clm_apply hv).fderiv

theorem differential (h : ContDiff ℝ ∞ F) (k : ContDiff ℝ ∞ G) (x : Square) :
    fderiv ℝ (potential F G j) x e + fderiv ℝ (-potential F G e) x j = flux F G x := by
  rw [fderiv_neg, _root_.neg_apply, potential_deriv h k,potential_deriv h k,twice k,twice k,
    (k.contDiffAt.isSymmSndFDerivAt (by simp)).eq e j, flux]
  ring

end Periods
end Holonomy.Goldman
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
