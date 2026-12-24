import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPointRegularValue
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! A nonempty smooth locus for every reduced source meeting a generic point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.SmoothingDensity

local notation:max "pt " R:max => Spec (CommRingCat.of R)
variable {X Y : Scheme.{0}} [IsReduced X] [IsReduced Y]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (q : Y ⟶ X) [LocallyOfFinitePresentation q]


include p in
theorem smooth_at_generic (z : Y) (hz : z ∈ genericPoints Y) (hx : q z ∈ genericPoints X) :
    z ∈ q.smoothLocus := by
  have := LocallyOfFiniteType.stalkMap q z
  rw [Scheme.Hom.mem_smoothLocus]
  algebraize [(q.stalkMap z).hom]
  let _ : Field (X.presheaf.stalk (q z)) :=
    (isField_stalk_of_closure_mem_irreducibleComponents X (q z) hx).toField
  let _ : Field (Y.presheaf.stalk z) :=
    (isField_stalk_of_closure_mem_irreducibleComponents Y z hz).toField
  let c := (X.presheaf.germ ⊤ (q z) trivial).hom.comp (complexGroundScalar p)
  let _ : CharZero (X.presheaf.stalk (q z)) := charZero_of_injective_ringHom c.injective
  exact Algebra.FormallySmooth.of_perfectField

include p in
theorem smooth_of_meets (y : Y) (hy : q y ∈ genericPoints X) :
    (q.smoothLocus : Set Y).Nonempty := by
  let C : irreducibleComponents Y := ⟨_, irreducibleComponent_mem_irreducibleComponents y⟩
  let z := genericPoints.ofComponent C
  have hz : z.val ⤳ y := by
    rw [specializes_iff_mem_closure, genericPoints.isGenericPoint_ofComponent C]
    exact mem_irreducibleComponent
  have he : closure {q z.val} = closure {q y} := by
    have hs : closure {q y} ⊆ closure {q z.val} :=
      closure_minimal (Set.singleton_subset_iff.mpr
        ((hz.map q.continuous).mem_closed isClosed_closure (subset_closure (Set.mem_singleton _))))
          isClosed_closure
    exact Set.Subset.antisymm ((show closure {q y} ∈ irreducibleComponents X from hy).2
      isIrreducible_singleton.closure hs) hs
  exact ⟨z.val, smooth_at_generic p q _ z.property
    (show closure {q z.val} ∈ irreducibleComponents X by rw [he]; exact hy)⟩

include p in
theorem dense_complement (h : ¬ (q.smoothLocus : Set Y).Nonempty) :
    Dense (Set.range q)ᶜ := by
  have hm : genericPoints X ⊆ (Set.range q)ᶜ := by
    rintro _ hx ⟨y, rfl⟩
    exact h (smooth_of_meets p q y hx)
  exact Dense.mono hm (dense_iff_closure_eq.mpr genericPoints.closure)

end WP.AlgebraicGeometry.MarkedCurves.SmoothingDensity
