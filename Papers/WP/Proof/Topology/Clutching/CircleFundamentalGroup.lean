import Papers.WP.Proof.Topology.Clutching.CircleLoopClassification
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

noncomputable section
namespace WP.CircleLift
open Set Topology
open scoped unitInterval

theorem angleLift_trans_endpoint (γ δ : Path (1 : Circle) 1) :
    angleLift (γ.trans δ) 1 = angleLift γ 1 + angleLift δ 1 := by
  have hp := Circle.isCoveringMap_exp.liftPath_trans Circle.exp_zero.symm γ δ
  have he := congrArg (fun f : C(I,ℝ) => f 1) hp
  simp only [ContinuousMap.coe_coe,Path.target] at he
  change angleLift (γ.trans δ) 1 = Circle.isCoveringMap_exp.liftPath δ
    (angleLift γ 1) _ 1 at he
  rw [he]
  have hl : (fun t => angleLift γ 1 + angleLift δ t) =
      Circle.isCoveringMap_exp.liftPath δ (angleLift γ 1)
        (by simpa using (angleLift_lifts γ 1).symm) := by
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff _).mpr
    refine ⟨continuous_const.add (angleLift δ).continuous,?_,?_⟩
    · funext t
      simp only [Function.comp_apply,Circle.exp_add,angleLift_lifts,Path.target,one_mul]
      rfl
    · rw [angleLift_zero,add_zero]
  exact (congr_fun hl 1).symm

theorem winding_trans (γ δ : Path (1 : Circle) 1) :
    winding (γ.trans δ) = winding γ + winding δ := by
  apply winding_eq_of_endpoint
  rw [angleLift_trans_endpoint,angleLift_endpoint_eq,angleLift_endpoint_eq,Int.cast_add,add_mul]

/-- Winding descends to Mathlib's original quotient by actual relative path homotopy. -/
def windingClass : Path.Homotopic.Quotient (1 : Circle) 1 → ℤ :=
  Quotient.lift winding (fun _ _ h => winding_homotopic h)

theorem windingClass_mk (γ : Path (1 : Circle) 1) :
    windingClass (Path.Homotopic.Quotient.mk γ) = winding γ := rfl

/-- A genuine classification of the original path homotopy quotient, not a new relation
defined by equality of winding integers. -/
def windingClassEquiv : Path.Homotopic.Quotient (1 : Circle) 1 ≃ ℤ where
  toFun := windingClass
  invFun n := Path.Homotopic.Quotient.mk (turnLoop n)
  left_inv q := by
    induction q using Path.Homotopic.Quotient.ind with
    | mk γ => exact Quotient.sound (homotopic_turnLoop_winding γ).symm
  right_inv := winding_turnLoop

theorem windingClassEquiv_mk (γ : Path (1 : Circle) 1) :
    windingClassEquiv (Path.Homotopic.Quotient.mk γ) = winding γ := rfl

/-- The actual circle fundamental group, with Mathlib's path-concatenation multiplication,
is isomorphic to the multiplicative type tag of the additive integers. -/
def circleFundamentalGroupEquiv : FundamentalGroup Circle 1 ≃* Multiplicative ℤ where
  toFun q := Multiplicative.ofAdd (windingClass q)
  invFun n := Path.Homotopic.Quotient.mk (turnLoop (Multiplicative.toAdd n))
  left_inv := windingClassEquiv.left_inv
  right_inv := windingClassEquiv.right_inv
  map_mul' p q := by
    induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    induction q using Path.Homotopic.Quotient.ind with | mk δ =>
    change Multiplicative.ofAdd (winding (δ.trans γ)) =
      Multiplicative.ofAdd (winding γ + winding δ)
    rw [winding_trans,add_comm]

theorem circleFundamentalGroupEquiv_loop (γ : Path (1 : Circle) 1) :
    circleFundamentalGroupEquiv (Path.Homotopic.Quotient.mk γ) =
      Multiplicative.ofAdd (winding γ) := rfl

end WP.CircleLift
