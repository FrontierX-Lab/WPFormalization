import Papers.WP.Proof.Topology.IntegralWindingCoordinates
import Hatcher.VanKampen.WedgeFundamentalGroup
import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-! One signed period of an actual additive circle generates its based group. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open FundamentalGroup unitInterval

namespace WP.Topology

/-- The original basepoint, followed by one signed physical period. -/
def periodCircleLoop (r a : ℝ) : Path (a : AddCircle r) (a : AddCircle r) where
  toFun t := ((a + r * t.val : ℝ) : AddCircle r)
  continuous_toFun := (AddCircle.continuous_mk' r).comp (by fun_prop)
  source' := by change ((a + r * 0 : ℝ) : AddCircle r) = a; simp
  target' := by
    change ((a + r * 1 : ℝ) : AddCircle r) = a
    rw [mul_one,AddCircle.coe_add,AddCircle.coe_period,add_zero]

/-- Normalize a signed period and its original basepoint together. -/
def periodCircleNormalize (r a : ℝ) (hr : r ≠ 0) : AddCircle r ≃ₜ Circle :=
  ((Homeomorph.subRight (a : AddCircle r)).trans
    (AddCircle.homeomorphAddCircle r 1 hr one_ne_zero)).trans
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero)

theorem periodCircleNormalize_loop (r a : ℝ) (hr : r ≠ 0) (t : I) :
    periodCircleNormalize r a hr (periodCircleLoop r a t) =
      Hatcher.Circle.expMap t.val := by
  change AddCircle.homeomorphCircle one_ne_zero
    (AddCircle.homeomorphAddCircle r 1 hr one_ne_zero
      (((a + r * t.val : ℝ) : AddCircle r) - (a : AddCircle r))) = _
  rw [←AddCircle.coe_sub,add_sub_cancel_left,AddCircle.homeomorphAddCircle_apply_mk]
  have h : r * t.val * (r⁻¹ * 1) = t.val := by field_simp
  rw [h,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one,
    Hatcher.Circle.expMap_apply]

theorem periodCircleNormalize_base (r a : ℝ) (hr : r ≠ 0) :
    periodCircleNormalize r a hr (a : AddCircle r) = 1 := by
  rw [←(periodCircleLoop r a).source,periodCircleNormalize_loop]
  exact Hatcher.Circle.expMap_zero

/-- Integral winding for the signed period circle at its given actual point. -/
def periodCircleFundamentalEquiv (r a : ℝ) (hr : r ≠ 0) :
    FundamentalGroup (AddCircle r) (a : AddCircle r) ≃* Multiplicative ℤ :=
  (Hatcher.fundamentalGroupMulEquivOfHomotopyEquivOfEq
    (periodCircleNormalize r a hr).toHomotopyEquiv _ _ (periodCircleNormalize_base r a hr)).trans
      Hatcher.Circle.fundamentalGroupEquivInt

theorem periodCircleFundamentalEquiv_loop (r a : ℝ) (hr : r ≠ 0) :
    periodCircleFundamentalEquiv r a hr
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodCircleLoop r a))) =
        Multiplicative.ofAdd 1 := by
  let h := periodCircleNormalize r a hr
  let b : h.toHomotopyEquiv.toFun (a : AddCircle r) = 1 := periodCircleNormalize_base r a hr
  have he : (((periodCircleLoop r a).map h.continuous).cast b.symm b.symm) =
      Hatcher.Circle.loopOfInt 1 := by
    apply Path.ext
    funext t
    change h (periodCircleLoop r a t) = Hatcher.Circle.expMap (((1 : ℤ) : ℝ) * t.val)
    rw [Int.cast_one,one_mul]
    exact periodCircleNormalize_loop r a hr t
  change Hatcher.Circle.fundamentalGroupEquivInt
    (Hatcher.fundamentalGroupMulEquivOfHomotopyEquivOfEq h.toHomotopyEquiv _ _ b _) = _
  rw [Hatcher.fundamentalGroupMulEquivOfHomotopyEquivOfEq_apply,
    FundamentalGroup.mapOfEq_apply,←Path.Homotopic.Quotient.mk_map,
    ←Path.Homotopic.Quotient.mk_cast]
  change Hatcher.Circle.fundamentalGroupEquivInt
    (Path.Homotopic.Quotient.mk (((periodCircleLoop r a).map h.continuous).cast b.symm b.symm)) = _
  rw [he,Hatcher.Circle.fundamentalGroupEquivInt_apply]
  exact congrArg Multiplicative.ofAdd (Hatcher.Circle.windingNumberFun_loopOfInt 1)

end WP.Topology
