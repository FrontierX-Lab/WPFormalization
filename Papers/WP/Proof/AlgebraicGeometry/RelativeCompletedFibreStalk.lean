import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Papers.WP.Proof.AlgebraicGeometry.RelativeFibreStalk
import Papers.WP.Proof.AlgebraicGeometry.RelativeAdicCompletionQuotient

/-! The completed closed fibre is the completion of the actual scheme-fibre stalk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry AdicCompletion CategoryTheory IsLocalRing

universe u

namespace WP.AlgebraicGeometry

/-- The actual scheme-fibre stalk completion identifies with the closed fibre of the original completed relative stalk map, preserving original base scalars. -/
def relativeCompletedFibreStalkEquiv {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    [IsNoetherianRing (S.presheaf.stalk (f x))] [LocallyOfFiniteType f] :
    let R := S.presheaf.stalk (f x)
    let Q := X.presheaf.stalk x
    let F := (f.fiber (f x)).presheaf.stalk (f.asFiber x)
    let Rc := AdicCompletion (maximalIdeal R) R
    let Qc := AdicCompletion (maximalIdeal Q) Q
    let Fc := AdicCompletion (maximalIdeal F) F
    let g := (f.stalkMap x).hom
    let j := (relativeFibreStalkMap f x).hom
    let G := adicCompletionMap_of_map_le g (maximalIdeal R) (maximalIdeal Q) (map_maximalIdeal_le g)
    letI : Algebra R Qc := ((algebraMap Q Qc).comp g).toAlgebra
    letI : Algebra R Fc := ((algebraMap F Fc).comp (j.comp g)).toAlgebra
    (Qc ⧸ (maximalIdeal Rc).map G) ≃ₐ[R] Fc := by
  intro R Q F Rc Qc Fc g j G
  let : Algebra R Q := g.toAlgebra
  have hFin : (algebraMap R Q).EssFiniteType := LocallyOfFiniteType.stalkMap f x
  let : Algebra.EssFiniteType R Q := RingHom.essFiniteType_algebraMap.mp hFin
  let : IsNoetherianRing Q := Algebra.EssFiniteType.isNoetherianRing R Q
  have hj : Function.Surjective j := relativeFibreStalkMap_surjective f x
  let : IsNoetherianRing F := isNoetherianRing_of_surjective Q F j hj
  let : IsLocalHom j := .of_surjective j hj
  have hI : (maximalIdeal Rc).map G = (RingHom.ker j).map (algebraMap Q Qc) := by
    rw [localCompletionMap_maximalIdeal, relativeFibreStalkMap_kernel]
  let e := (Ideal.quotEquivOfEq hI).trans (localCompletionMap_quotientKernelEquiv j hj)
  letI : Algebra R Qc := ((algebraMap Q Qc).comp g).toAlgebra
  letI : Algebra R Fc := ((algebraMap F Fc).comp (j.comp g)).toAlgebra
  refine { __ := e, commutes' := fun r => ?_ }
  change e (Ideal.Quotient.mk _ (algebraMap Q Qc (g r))) = algebraMap F Fc (j (g r))
  rw [show e = _ from rfl, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  exact localCompletionMap_quotientKernelEquiv_mk j hj (g r)

end WP.AlgebraicGeometry
