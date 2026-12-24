import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.FunctionField

/-! The true geometric curve has genuine closed rational points away
from any finite family of original closed points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Every finite set of original closed points of a genuine integral
curve misses another original rational point. -/
theorem exists_actualIntegralCurve_rationalPoint_outside_finite_closed
    {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (hd : topologicalKrullDim X = 1) {S : Set X} (hFinite : S.Finite)
    (hClosed : ∀ x ∈ S, IsClosed ({x} : Set X)) :
    ∃ p : Spec (CommRingCat.of K) ⟶ X,
      p ≫ q = 𝟙 _ ∧ p (IsLocalRing.closedPoint K) ∉ S := by
  let _ : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace q
  have hC : IsClosed S := by
    rw [← S.biUnion_of_singleton]
    exact hFinite.isClosed_biUnion hClosed
  have hgen : genericPoint ↥X ∉ S := by
    intro h
    have hcl := hClosed _ h
    have hAll : ({genericPoint ↥X} : Set X) = Set.univ :=
      hcl.closure_eq.symm.trans (genericPoint_closure ↥X)
    let _ : Subsingleton ↥X := ⟨fun y z =>
      (Set.mem_singleton_iff.mp (hAll.symm ▸ Set.mem_univ y)).trans
        (Set.mem_singleton_iff.mp (hAll.symm ▸ Set.mem_univ z)).symm⟩
    have h0 := topologicalKrullDim_zero_of_discreteTopology ↥X
    rw [hd] at h0
    norm_num at h0
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints (Z := Sᶜ)
    ⟨genericPoint _, hgen⟩ hC.isOpen_compl.isLocallyClosed
  let p := pointOfClosedPoint q x hxc
  refine ⟨p, pointOfClosedPoint_comp q x hxc, ?_⟩
  change pointOfClosedPoint q x hxc (IsLocalRing.closedPoint K) ∉ S
  rwa [pointOfClosedPoint_apply]

end WP.AlgebraicGeometry.MarkedCurves
