import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedMarksDiagonal
import Papers.WP.Proof.AlgebraicGeometry.ActualDisjointClosedMarkingIdeals
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicDenseCanonicalInclusion

/-! The old and new summands in the actual effective divisor of sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open AlgebraicGeometry.Scheme.IdealSheafData
open TopologicalSpace

namespace Fresh

variable {S : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))

abbrev old (h : HasFiniteGeometricAutomorphisms
    (actualPrestableSelectedMarks Fin.castSuccEmb F)) :=
  actualStableSelectedMarks Fin.castSuccEmb F h

abbrev last := F.prestable.marks (Fin.last n)

instance last_closed : IsClosedImmersion (last F) :=
  stableMarked_section_isClosedImmersion F _

abbrev previous (h : HasFiniteGeometricAutomorphisms
    (actualPrestableSelectedMarks Fin.castSuccEmb F)) : F.prestable.curve.IdealSheafData :=
  actualStableMarkingDivisorIdeal (old F h)

theorem sum_divisor :
    actualStableMarkingDivisorIdeal F = previous F h * (last F).ker := by
  rw [actualStableMarkingDivisorIdeal, Fin.prod_univ_castSucc]
  rfl

theorem divisor_le : actualStableMarkingDivisorIdeal F ≤ previous F h := by
  rw [actualStableMarkingDivisorIdeal_eq_iInf, previous, actualStableMarkingDivisorIdeal_eq_iInf]
  exact le_iInf fun j => iInf_le _ j.castSucc

private theorem off_product {X : Scheme.{0}} {ι : Type} (J : ι → X.IdealSheafData)
    (x : X) (hx : ∀ i, x ∉ (J i).support) (s : Finset ι) :
    x ∉ (∏ i ∈ s, J i).support := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact Set.notMem_empty x
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, support_mul]
    exact fun h' => Or.elim h' (hx i) ih

theorem last_disjoint :
    Disjoint (Set.range (last F)) (Set.range (previous F h).subschemeι) := by
  rw [range_subschemeι]
  apply Set.disjoint_left.mpr
  intro x hx
  apply off_product (fun i => ((old F h).prestable.marks i).ker) x
  intro i
  let _ := stableMarked_section_isClosedImmersion F i.castSucc
  change x ∉ ((F.prestable.marks i.castSucc).ker.support : Set F.prestable.curve)
  rw [Scheme.Hom.support_ker,
    (F.prestable.marks i.castSucc).isClosedEmbedding.isClosed_range.closure_eq]
  exact Set.disjoint_left.mp (F.prestable.disjoint (Fin.castSucc_ne_last i).symm) hx

/-- The old logarithmic twist has no pole along the added section. -/
theorem last_pole_free (M : F.prestable.curve.Modules) :
    IsIso ((Scheme.Modules.pullback (last F)).map
      (actualStableMarkedLogarithmicTwist_inclusion (old F h) M)) :=
  actualStableMarkedLogarithmicTwist_inclusion_pullback_isIso_off_marks (old F h)
    M (last F) (last_disjoint F h)

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
