import Papers.WP.Proof.Topology.CanonicalOrientableIntegralBoundary

/-! Natural transport of a routed, based period loop under literal maps. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open FundamentalGroup

namespace WP.Topology.CanonicalOrientableBoundary

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Basepoint routing is a homomorphism on actual loop classes. -/
def routedLoopHom {x y : X} (p : Path x y) :
    FundamentalGroup X y →* FundamentalGroup X x :=
  (fundamentalGroupMulEquivOfPath p).symm.toMonoidHom

@[simp] theorem routedLoopHom_apply_mk {x y : X} (p : Path x y) (q : Path y y) :
    routedLoopHom p (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      routedLoopClass p q := by
  change (Path.Homotopic.Quotient.mk p).trans
      ((Path.Homotopic.Quotient.mk q).trans (Path.Homotopic.Quotient.mk p.symm)) =
    Path.Homotopic.Quotient.mk ((p.trans q).trans p.symm)
  rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans]
  exact (CategoryTheory.Category.assoc (obj := FundamentalGroupoid X)
    (W := FundamentalGroupoid.mk x) (X := FundamentalGroupoid.mk y)
    (Y := FundamentalGroupoid.mk y) (Z := FundamentalGroupoid.mk x)
    (Path.Homotopic.Quotient.mk p) (Path.Homotopic.Quotient.mk q)
    (Path.Homotopic.Quotient.mk p.symm)).symm

/-- An actual map sends routing and the based loop to their respective
images and preserves the actual given basepoint equalities. -/
theorem mapOfEq_routedLoopClass (F : C(X, Y)) {x y : X} {x' y' : Y}
    (hx : F x = x') (hy : F y = y') (p : Path x y) (q : Path y y) :
    FundamentalGroup.mapOfEq F hx (routedLoopClass p q) =
      routedLoopHom ((p.map F.continuous).cast hx.symm hy.symm)
        (FundamentalGroup.mapOfEq F hy (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))) := by
  let p' := (p.map F.continuous).cast hx.symm hy.symm
  let q' := (q.map F.continuous).cast hy.symm hy.symm
  have hMap : ((((p.trans q).trans p.symm).map F.continuous).cast hx.symm hx.symm) =
      ((p'.trans q').trans p'.symm) := by
    rw [Path.map_trans,Path.map_trans,←Path.map_symm p F.continuous,
      Path.cast_trans _ _ hx.symm hy.symm hx.symm,
      Path.cast_trans _ _ hx.symm hy.symm hy.symm,Path.cast_symm]
  unfold routedLoopClass
  rw [FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply,
    ←Path.Homotopic.Quotient.mk_map,←Path.Homotopic.Quotient.mk_map,
    ←Path.Homotopic.Quotient.mk_cast,←Path.Homotopic.Quotient.mk_cast,hMap]
  exact (routedLoopHom_apply_mk p' q').symm

/-- Composition transports the stated original basepoint equalities. -/
theorem mapOfEq_comp_eq {Z : Type} [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z))
    {x : X} {y : Y} {z : Z} (hf : f x = y) (hg : g y = z) :
    FundamentalGroup.mapOfEq (g.comp f) ((congrArg g hf).trans hg) =
      (FundamentalGroup.mapOfEq g hg).comp (FundamentalGroup.mapOfEq f hf) := by
  subst y
  subst z
  apply MonoidHom.ext
  intro u
  simp only [MonoidHom.comp_apply,FundamentalGroup.mapOfEq_apply,
    Path.Homotopic.Quotient.cast_rfl_rfl,Path.Homotopic.Quotient.map_comp]

end WP.Topology.CanonicalOrientableBoundary
