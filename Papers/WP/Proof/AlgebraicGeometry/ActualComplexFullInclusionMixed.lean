import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFullInclusionChern
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexEvenPullbackComponent

/-! Integration of arbitrary even products is preserved by a full chart inclusion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

variable {g n d : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g n}
  {P : Pieces Y d} {Q : Pieces Z d}


namespace FullInclusion
variable {R : P.Pairs} {S : Q.Pairs} {F : OpenSmoothChartMap (realDiagram R) (realDiagram S)}
    (h : FullInclusion R S F) {N : ℕ}


include h in
theorem integrate (U : FiniteCover P N) {M : ℕ} (V : FiniteCover Q M)
    (x : (realDiagram S).evenCohomologyRing) :
    (realDiagram R).integrateEven d (U.pair R) (F.pullbackEven x) =
      (realDiagram S).integrateEven d (V.pair S) x := by
  unfold OpenSmoothChartArrows.integrateEven
  rw [LinearMap.comp_apply, LinearMap.comp_apply,F.pullbackEven_component]
  exact h.pairing U V _


open scoped DirectSum
def product {A : Type} [CommRing A] (p : Fin n → A) (e : Fin n → ℕ) : A :=
  ∏ i, p i ^ e i

private theorem product_map {A B : Type} [CommRing A] [CommRing B]
    (f : B →+* A) (p : Fin n → A) (q : Fin n → B)
    (hp : ∀ i, f (q i) = p i) (e : Fin n → ℕ) : product p e = f (product q e) := by
  unfold product
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow,hp i]

def degree (R : P.Pairs) (U : FiniteCover P N)
    (p : Fin n → (realDiagram R).evenClass 1) (e : Fin n → ℕ) : ℝ :=
  (realDiagram R).integrateEven d (U.pair R)
    (@product n _ (realDiagram R).evenCohomologyCommRing
      (fun i => DirectSum.of (realDiagram R).evenClass 1 (p i)) e)

include h in
theorem mixed_eq (U : FiniteCover P N) {M : ℕ} (V : FiniteCover Q M)
    (p : Fin n → (realDiagram R).evenClass 1) (q : Fin n → (realDiagram S).evenClass 1)
    (hp : ∀ i, F.pullbackQuotient 2 (q i) = p i) (e : Fin n → ℕ) :
    degree R U p e = degree S V q e := by
  unfold degree
  refine Eq.trans ?_ (h.integrate U V _)
  refine congrArg ((realDiagram R).integrateEven d (U.pair R)) ?_
  refine @product_map n _ _ (realDiagram R).evenCohomologyCommRing
    (realDiagram S).evenCohomologyCommRing F.pullbackEven _ _ ?_ e
  intro i
  rw [F.pullbackEven_of]
  exact congrArg (DirectSum.of (realDiagram R).evenClass 1) (hp i)

end FullInclusion

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
