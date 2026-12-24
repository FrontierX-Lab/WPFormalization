import Papers.WP.Proof.AlgebraicGeometry.ActualRetainedComponentsFromOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualRetainedComponentNormalizationSmoothComparison

/-! The unchanged open of the original contraction supplies all the actual
retained normalizations and their maps into the original nodal image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev N {X : Scheme.{0}} (A : IrreducibleComponent X) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent A)

private abbrev v {X : Scheme.{0}} (A : IrreducibleComponent X) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent A) ≫
    actualReducedCurveComponentι A

private theorem generic_normalization_lifts {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p]
    (A : IrreducibleComponent X) : ∃ x : N A, v A x = (genericPoints.ofComponent A).val := by
  let f := actualReducedCurveComponentι A
  let ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent A)
  let _ : Surjective ν := actualIntegralSchemeNormalizationMap_surjective (f ≫ p)
  have hRange : Set.range f = A.val := by
    change Set.range (actualReducedCurveComponentι A) = A.val
    rw [actualReducedCurveComponentι, range_subschemeι]
    rfl
  have hx : (genericPoints.ofComponent A).val ∈ A.val :=
    (genericPoints.isGenericPoint_ofComponent A).mem
  obtain ⟨x, hx⟩ : (genericPoints.ofComponent A).val ∈ Set.range f := hRange.symm ▸ hx
  obtain ⟨u, hu⟩ := ν.surjective x
  exact ⟨u, by change f (ν u) = _; rw [hu, hx]⟩

set_option maxHeartbeats 4300000 in
-- Read the original generic comparison on both actual normalized components.
/-- The actual contraction away from its one new node identifies each retained
normalized component and commutes with the original maps into the target. -/
theorem exists_actualForgetOnlyMarkRetainedNormalizations_fromOpen
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {X Y : Scheme.{0}} [IsReduced X] [IsReduced Y] [IsNoetherian X] [IsNoetherian Y]
    (p : X ⟶ Spec (CommRingCat.of K)) (q : Y ⟶ Spec (CommRingCat.of K)) [IsProper p] [IsProper q]
    (hP : AtWorstNodal p) (hQ : AtWorstNodal q) (c : X ⟶ Y) (hc : c ≫ q = p)
    {n : ℕ} (e : Fin (n + 1 + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1 + 1))
    (z : Y) (hz : IsClosed ({z} : Set Y)) (hZ : ¬ SmoothAt q z)
    (hFibre : ∀ x, c x = z ↔ x ∈ (e j).val)
    (hOpen : IsIso (c ∣_ (⟨{z}ᶜ, hz.isOpen_compl⟩ : Y.Opens))) :
    ∃ e' : Fin (n + 1) ≃ IrreducibleComponent Y,
      ∃ E : ∀ i, N (e (j.succAbove i)) ≅ N (e' i),
        ∀ i, (E i).hom ≫ v (e' i) = v (e (j.succAbove i)) ≫ c := by
  classical
  let W : Y.Opens := ⟨{z}ᶜ, hz.isOpen_compl⟩
  let _ : IsIso (c ∣_ W) := hOpen
  have hg (y : genericPoints Y) : y.val ∈ W := actualGenericPoints_avoid_nonsmooth q hQ z hZ y
  have hC (x : X) : c x ∈ W ↔ x ∉ (e j).val := not_congr (hFibre x)
  obtain ⟨e', he'⟩ := exists_actualRetainedComponents_of_complementIso c W hg e j hC
  have hIso (i : Fin (n + 1)) : ∃ E : N (e (j.succAbove i)) ≅ N (e' i),
      E.hom ≫ v (e' i) = v (e (j.succAbove i)) ≫ c := by
    let A := e (j.succAbove i)
    let B := e' i
    obtain ⟨x, hx⟩ := generic_normalization_lifts p A
    obtain ⟨y, hy⟩ := generic_normalization_lifts q B
    have hxs : v A x ∈ actualNodalSmoothComplement p := by
      change v A x ∉ Set.range (actualNodalSingularι p)
      rw [hx, actualNodalSingularι_range]
      exact fun h => h (actualNodal_componentGenericPoint_smoothAt p hP A.property
        (genericPoints.isGenericPoint_ofComponent A))
    have hys : v B y ∈ actualNodalSmoothComplement q := by
      change v B y ∉ Set.range (actualNodalSingularι q)
      rw [hy, actualNodalSingularι_range]
      exact fun h => h (actualNodal_componentGenericPoint_smoothAt q hQ B.property
        (genericPoints.isGenericPoint_ofComponent B))
    have hyW : v B y ∈ W := hy.symm ▸ hg (genericPoints.ofComponent B)
    have hxy : c (v A x) = v B y := by
      rw [hx, hy]
      exact he' i
    exact exists_actualRetainedComponentNormalizationIso_of_smoothPoint p q hP hQ c hc
      e e' (j.succAbove i) i W x y hxs hys hyW hxy
  choose E hE using hIso
  exact ⟨e', E, hE⟩

end WP.AlgebraicGeometry.MarkedCurves
