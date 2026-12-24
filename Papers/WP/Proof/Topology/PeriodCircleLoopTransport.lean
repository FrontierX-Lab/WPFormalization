import Papers.WP.Proof.Topology.PeriodCircleLoopGenerator
import Mathlib.Algebra.Group.Int.Units

/-! Transport of the genuine signed period under an actual circle homeomorphism. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open FundamentalGroup

namespace WP.Topology

/-- A circle homeomorphism transports the actual once-traversing loop to
the actual period loop or its inverse, at the translated basepoint. -/
theorem periodCircleHomeomorph_preserves_generator_up_to_sign
    {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (e : AddCircle r ≃ₜ AddCircle s)
    (a b : ℝ) (h : e (a : AddCircle r) = (b : AddCircle s)) :
    let F := Hatcher.fundamentalGroupMulEquivOfHomotopyEquivOfEq e.toHomotopyEquiv
      (a : AddCircle r) (b : AddCircle s) h
    ∃ u : ℤ, IsUnit u ∧
      F (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodCircleLoop r a))) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodCircleLoop s b)) ^ u := by
  let F := Hatcher.fundamentalGroupMulEquivOfHomotopyEquivOfEq e.toHomotopyEquiv
    (a : AddCircle r) (b : AddCircle s) (show e.toHomotopyEquiv.toFun _ = _ from h)
  let A := periodCircleFundamentalEquiv r a hr
  let B := periodCircleFundamentalEquiv s b hs
  let p : FundamentalGroup (AddCircle r) (a : AddCircle r) :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodCircleLoop r a))
  let q : FundamentalGroup (AddCircle s) (b : AddCircle s) :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (periodCircleLoop s b))
  let Z := (A.symm.trans F).trans B
  let u := (Z (Multiplicative.ofAdd 1)).toAdd
  have hZ (k : ℤ) : (Z (Multiplicative.ofAdd k)).toAdd = k * u := by
    have hk : Multiplicative.ofAdd k = Multiplicative.ofAdd (1 : ℤ) ^ k := by
      change k = k • (1 : ℤ)
      simp
    rw [hk,map_zpow,toAdd_zpow,zsmul_eq_mul]
    simp [u]
  obtain ⟨v,hv⟩ := Z.surjective (Multiplicative.ofAdd 1)
  have huv : v.toAdd * u = 1 := (hZ v.toAdd).symm.trans (congrArg Multiplicative.toAdd hv)
  have hu : IsUnit u := isUnit_iff_dvd_one.mpr ⟨v.toAdd,by rw [mul_comm,huv]⟩
  have hp : A p = Multiplicative.ofAdd 1 := periodCircleFundamentalEquiv_loop r a hr
  have hq : B q = Multiplicative.ofAdd 1 := periodCircleFundamentalEquiv_loop s b hs
  refine ⟨u,hu,B.injective ?_⟩
  rw [map_zpow,hq]
  have he : Z (Multiplicative.ofAdd 1) = B (F p) := by
    change B (F (A.symm (Multiplicative.ofAdd 1))) = _
    rw [←hp,A.symm_apply_apply]
  rw [←he]
  change u = u • (1 : ℤ)
  simp

end WP.Topology
