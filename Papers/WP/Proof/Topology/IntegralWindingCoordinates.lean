import Hatcher.Circle.FundamentalGroup

/-! Routing the basepoint preserves the integral winding of the original loop. -/

noncomputable section

open FundamentalGroup unitInterval

namespace WP.Topology

variable {X : Type} [TopologicalSpace X]

/-- Hatcher's integral winding character after applying the original
circle map. The supplied equality transports only the basepoint. -/
def windingCharacter (F : C(X, Circle)) {x : X} (hx : F x = 1) :
    FundamentalGroup X x →* Multiplicative ℤ :=
  Hatcher.Circle.fundamentalGroupEquivInt.toMonoidHom.comp (FundamentalGroup.mapOfEq F hx)

/-- Routing a literal traversed circle to the basepoint leaves its
integer degree unchanged. Both actual basepoints are sent to one. -/
theorem windingCharacter_routed_loop (F : C(X, Circle)) {x y : X} (hx : F x = 1)
    (hy : F y = 1) (p : Path x y) (q : Path y y) (n : ℤ)
    (hq : ∀ t, F (q t) = Hatcher.Circle.expMap ((n : ℝ) * t.val)) :
    windingCharacter F hx (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((p.trans q).trans p.symm))) = Multiplicative.ofAdd n := by
  let f := Hatcher.Circle.fundamentalGroupEquivInt
  let β : Path (1 : Circle) 1 := (p.map F.continuous).cast hx.symm hy.symm
  have hq' : (q.map F.continuous).cast hy.symm hy.symm = Hatcher.Circle.loopOfInt n := by
    apply Path.ext
    funext t
    exact hq t
  have hMap : ((((p.trans q).trans p.symm).map F.continuous).cast hx.symm hx.symm) =
      ((β.trans (Hatcher.Circle.loopOfInt n)).trans β.symm) := by
    rw [Path.map_trans,Path.map_trans,←Path.map_symm p F.continuous,
      Path.cast_trans _ _ hx.symm hy.symm hx.symm,
      Path.cast_trans _ _ hx.symm hy.symm hy.symm,Path.cast_symm,hq']
  change f (FundamentalGroup.mapOfEq F hx _) = _
  rw [FundamentalGroup.mapOfEq_apply,←Path.Homotopic.Quotient.mk_map,
    ←Path.Homotopic.Quotient.mk_cast,hMap]
  let g : FundamentalGroup Circle 1 := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)
  let w : FundamentalGroup Circle 1 := FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (Hatcher.Circle.loopOfInt n))
  have he : (Path.Homotopic.Quotient.mk ((β.trans (Hatcher.Circle.loopOfInt n)).trans β.symm) :
      FundamentalGroup Circle 1) = g⁻¹ * (w * g) := by
    rfl
  rw [he,map_mul,map_inv,map_mul]
  change (f g)⁻¹ * (f w * f g) = Multiplicative.ofAdd n
  rw [mul_comm (f w),←mul_assoc,inv_mul_cancel,one_mul]
  rw [Hatcher.Circle.fundamentalGroupEquivInt_apply]
  exact congrArg Multiplicative.ofAdd (Hatcher.Circle.windingNumberFun_loopOfInt n)

end WP.Topology
