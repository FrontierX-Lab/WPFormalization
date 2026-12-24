import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedMarkedDivisorComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierSum
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionSmoothRelativeDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothRelativeDimensionEquality
import Papers.WP.Proof.AlgebraicGeometry.IdealSheafComapProduct

/-! The original marking divisor and the actual normalized conductor
multiply to the entire special divisor on the original component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable
open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1400000 in
-- Compare the genuine smooth dimension with the smooth chart at the generic point of a component.
/-- A smooth open of an actual nodal field curve has relative dimension
one at every original point. -/
theorem actualNodal_smoothOpen_smoothAt {K : Type} [Field K] {X U : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) (hNodal : AtWorstNodal q) (i : U ⟶ X)
    [IsOpenImmersion i] [Smooth (i ≫ q)] (z : U) : SmoothAt q (i z) := by
  obtain ⟨V, d, hz, hd⟩ := actualSmooth_exists_fixedRelativeDimensionNeighbourhood (i ≫ q) z
  let f := V.ι ≫ i
  let z₀ : V := ⟨z, hz⟩
  let S := irreducibleComponent (i z)
  have hS : S ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents _
  let η := hS.1.genericPoint
  have hη : IsGenericPoint η S :=
    hS.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hS)
  have hSp : η ⤳ i z := hη.specializes mem_irreducibleComponent
  have hRange : η ∈ Set.range f :=
    hSp.mem_open f.isOpenEmbedding.isOpen_range ⟨z₀, rfl⟩
  obtain ⟨w, hw⟩ := hRange
  obtain ⟨W, j, hj, t, ht, h₁⟩ := actualNodal_componentGenericPoint_smoothAt q hNodal hS hη
  let _ : IsOpenImmersion j := hj
  let _ : SmoothOfRelativeDimension 1 (j ≫ q) := h₁
  let _ : SmoothOfRelativeDimension d (f ≫ q) := by
    rw [Category.assoc]
    exact hd
  obtain ⟨a, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := j)
    w t (hw.trans ht.symm)
  let r := pullback.fst f j ≫ f ≫ q
  let _ : SmoothOfRelativeDimension d r := by
    rw [← zero_add d]
    infer_instance
  let _ : SmoothOfRelativeDimension 1 r := by
    have hr : r = pullback.snd f j ≫ j ≫ q := by
      dsimp only [r]
      rw [← Category.assoc, pullback.condition, Category.assoc]
    rw [hr]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (pullback.snd f j ≫ j ≫ q))
  have hD := WP.AlgebraicGeometry.actualSmoothRelativeDimension_eq_of_point r a d 1
  exact ⟨_, f, inferInstance, z₀, rfl, hD ▸ (inferInstance : SmoothOfRelativeDimension d (f ≫ q))⟩

private theorem comapProduct {X Y : Scheme.{0}} (f : X ⟶ Y) {J : Type}
    (s : Finset J) (I : J → Y.IdealSheafData) :
    (∏ j ∈ s, I j).comap f = ∏ j ∈ s, (I j).comap f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Scheme.IdealSheafData.comap_top _
  | insert j t hj h => simp [Finset.prod_insert hj, idealSheafComap_mul, h]

private theorem affineProduct {X : Scheme.{0}} (U : X.affineOpens) {J : Type}
    (s : Finset J) (I : J → X.IdealSheafData) :
    (∏ j ∈ s, I j).ideal U = ∏ j ∈ s, (I j).ideal U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj h => simp [Finset.prod_insert hj, h]

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {g m n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g m)
  [IsReduced F.prestable.curve] [IsNoetherian F.prestable.curve]
  (e : Fin (n + 1) ≃ IrreducibleComponent F.prestable.curve) (j : Fin (n + 1))

private abbrev q := F.prestable.projection
private abbrev s := F.prestable.marks
private abbrev v := Sigma.ι
  (fun k ↦ actualIntegralSchemeNormalization (actualReducedCurveComponent (e k))) j ≫
    actualReducedCurveComponentNormalizationMap e

private instance : IsProper (q F) := F.prestable.proper
private abbrev δ := actualNormalizedComponentSpecialDivisorι (q F) e (s F) j F.prestable.section_eq

set_option maxHeartbeats 1800000 in
-- Compare the genuine affine ideal sheaves using the exact ordered-mark and conductor product.
omit [IsAlgClosed K] in
/-- The actual finite special divisor has the product of the actual
normalized conductor and the original marked divisor pulled back to
this same original normalized component. -/
theorem actualStableNormalizedSpecialDivisor_ideal_eq_conductor_mul_marking
    (hNodal : AtWorstNodal (q F)) :
    (δ F e j).ker = (actualNormalizedComponentConductorι (q F) e j).ker *
      (actualStableMarkingDivisorIdeal F).comap (v F e j) := by
  have hSmooth (k : Fin m) : SmoothAt (q F) (s F k (IsLocalRing.closedPoint K)) := by
    let C := F.prestable.smoothMarks k
    let _ : IsOpenImmersion C.j := C.open_j
    let _ : Smooth (C.j ≫ q F) := C.smooth
    have h := actualNodal_smoothOpen_smoothAt (q F) hNodal C.j
      (C.sectionLift (IsLocalRing.closedPoint K))
    change SmoothAt (q F) ((C.sectionLift ≫ C.j) (IsLocalRing.closedPoint K)) at h
    rw [C.factor] at h
    exact h
  apply Scheme.IdealSheafData.ext
  funext U
  rw [actualNormalizedComponentSpecialDivisor_ideal_eq_product (q F) e (s F) j
    F.prestable.section_eq hNodal hSmooth F.prestable.disjoint U]
  change _ = (actualNormalizedComponentConductorι (q F) e j).ker.ideal U *
    ((actualStableMarkingDivisorIdeal F).comap (v F e j)).ideal U
  unfold actualStableMarkingDivisorIdeal
  rw [comapProduct, affineProduct]

end WP.AlgebraicGeometry.MarkedCurves
