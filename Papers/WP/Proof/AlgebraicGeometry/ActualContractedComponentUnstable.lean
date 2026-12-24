import Papers.WP.Proof.AlgebraicGeometry.ActualBridgeGenusFromRetainedBranches
import Papers.WP.Proof.AlgebraicGeometry.ActualRetainedComponentBranchEquivalence
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkRetainedNormalizationsFromOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNumericalStabilityOfFiniteAutomorphisms

/-! A contraction preserving the genus of a nodal curve detects instability
of the component it contracts, even before identifying the singularity of its image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev noMarks (K : Type) [Field K] (X : Scheme.{0}) :
    Fin 0 → (Spec (CommRingCat.of K) ⟶ X) := Fin.elim0

private abbrev N {X : Scheme.{0}} (A : IrreducibleComponent X) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent A)

private abbrev v {X : Scheme.{0}} (A : IrreducibleComponent X) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent A) ≫
    actualReducedCurveComponentι A

private theorem componentRange {X : Scheme.{0}} (A : IrreducibleComponent X) :
    Set.range (actualReducedCurveComponentι A) = A.val := by
  rw [actualReducedCurveComponentι, range_subschemeι]
  rfl

/-- Generic points of a nodal curve avoid every closed point, even a smooth one. -/
theorem actualNodalGenericPoints_avoid_closed {K : Type} [Field K] [IsAlgClosed K]
    {Y : Scheme.{0}} [IsNoetherian Y] [IsReduced Y]
    (q : Y ⟶ Spec (CommRingCat.of K)) (hQ : AtWorstNodal q)
    (z : Y) (hz : IsClosed ({z} : Set Y)) (y : genericPoints Y) : y.val ≠ z := by
  intro he
  let B := genericPoints.component y
  let A := actualReducedCurveComponent B
  let i := actualReducedCurveComponentι B
  have h : topologicalKrullDim A = 1 := actualNodal_closedComponent_dimension_eq_one q hQ i
    ((componentRange B).symm ▸ B.property)
  have hsub : B.val ⊆ {z} :=
    ((genericPoints.isGenericPoint y).mem_closed_set_iff hz).mp he
  have hi (a : A) : i a = z := hsub ((componentRange B) ▸ Set.mem_range_self a)
  let _ : PartialOrder ↥A := specializationOrder ↥A
  have hdim : 1 ≤ topologicalKrullDim A := h.ge
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := A)),
    Order.one_le_krullDim_iff] at hdim
  obtain ⟨a, b, hab⟩ := hdim
  exact hab.ne (i.isClosedEmbedding.injective ((hi a).trans (hi b).symm))

private theorem genericLift {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p]
    (hP : AtWorstNodal p) (A : IrreducibleComponent X) :
    ∃ x : N A, v A x = (genericPoints.ofComponent A).val ∧
      v A x ∈ actualNodalSmoothComplement p := by
  let f := actualReducedCurveComponentι A
  let a := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent A)
  let _ : Surjective a := actualIntegralSchemeNormalizationMap_surjective (f ≫ p)
  have hu := (genericPoints.isGenericPoint_ofComponent A).mem
  obtain ⟨u, hu⟩ : (genericPoints.ofComponent A).val ∈ Set.range f :=
    (componentRange A).symm ▸ hu
  obtain ⟨x, hx⟩ := a.surjective u
  have h : v A x = (genericPoints.ofComponent A).val := by
    change f (a x) = _
    rw [hx, hu]
  refine ⟨x, h, ?_⟩
  change v A x ∉ Set.range (actualNodalSingularι p)
  rw [h, actualNodalSingularι_range]
  exact fun hn => hn (actualNodal_componentGenericPoint_smoothAt p hP A.property
    (genericPoints.isGenericPoint_ofComponent A))

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {X Y : Scheme.{0}} [IsReduced X] [IsReduced Y] [IsNoetherian X] [IsNoetherian Y]
    (p : X ⟶ Spec (CommRingCat.of K)) (q : Y ⟶ Spec (CommRingCat.of K))
    [IsProper p] [IsProper q] {n : ℕ}
    (e : Fin (n + 1 + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1 + 1))
    (e' : Fin (n + 1) ≃ IrreducibleComponent Y)

set_option maxHeartbeats 3800000 in
-- Lift the generic points on both original schemes through their normalization maps.
private theorem retained
    (hP : AtWorstNodal p) (hQ : AtWorstNodal q) (c : X ⟶ Y) (hc : c ≫ q = p)
    (z : Y) (hz : IsClosed ({z} : Set Y))
    (hFibre : ∀ x, c x = z ↔ x ∈ (e j).val)
    (hOpen : IsIso (c ∣_ (⟨{z}ᶜ, hz.isOpen_compl⟩ : Y.Opens))) :
    ∃ d : Fin (n + 1) ≃ IrreducibleComponent Y,
      ∃ E : ∀ i, N (e (j.succAbove i)) ≅ N (d i),
        ∀ i, (E i).hom ≫ v (d i) = v (e (j.succAbove i)) ≫ c := by
  let W : Y.Opens := ⟨{z}ᶜ, hz.isOpen_compl⟩
  let _ : IsIso (c ∣_ W) := hOpen
  have hg (y : genericPoints Y) : y.val ∈ W := actualNodalGenericPoints_avoid_closed q hQ z hz y
  obtain ⟨d, hd⟩ := exists_actualRetainedComponents_of_complementIso c W hg e j
    (fun x => not_congr (hFibre x))
  have hi (i : Fin (n + 1)) : ∃ f : N (e (j.succAbove i)) ≅ N (d i),
      f.hom ≫ v (d i) = v (e (j.succAbove i)) ≫ c := by
    obtain ⟨x, hx, hx'⟩ := genericLift p hP (e (j.succAbove i))
    obtain ⟨y, hy, hy'⟩ := genericLift q hQ (d i)
    exact exists_actualRetainedComponentNormalizationIso_of_smoothPoint p q hP hQ c hc e d
      (j.succAbove i) i W x y hx' hy' (hy.symm ▸ hg (genericPoints.ofComponent (d i)))
      (by rw [hx, hy]; exact hd i)
  choose E hE using hi
  exact ⟨d, E, hE⟩

set_option maxHeartbeats 3800000 in
-- The inverse normalization isomorphism lifts each nonsmooth point on a retained branch.
/-- Each retained component has at least as many unmarked branches before contraction.
The marked fibre may contract to an arbitrary closed point of the target. -/
theorem actualRetainedNormalizedBranch_card_le
    (hP : AtWorstNodal p) (hQ : AtWorstNodal q)
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1)
    (c : X ⟶ Y) (hc : c ≫ q = p) (z : Y) (hz : IsClosed ({z} : Set Y))
    (hFibre : ∀ x, c x = z ↔ x ∈ (e j).val)
    (hOpen : IsIso (c ∣_ (⟨{z}ᶜ, hz.isOpen_compl⟩ : Y.Opens))) (i : Fin (n + 1))
    (E : N (e (j.succAbove i)) ≅ N (e' i))
    (hE : E.hom ≫ v (e' i) = v (e (j.succAbove i)) ≫ c) :
    Nat.card (originalNormalizedSpecialPoints q e' (noMarks K Y) i) ≤
      Nat.card (originalNormalizedSpecialPoints p e (noMarks K X) (j.succAbove i)) := by
  let k := j.succAbove i
  let W : Y.Opens := ⟨{z}ᶜ, hz.isOpen_compl⟩
  let U := c ⁻¹ᵁ W
  let _ : IsIso (c ∣_ W) := hOpen
  let _ : IsOpenImmersion (U.ι ≫ c) := by
    rw [← morphismRestrict_ι c W]
    infer_instance
  have lift (y : N (e' i)) (hs : ¬ SmoothAt q (v (e' i) y)) :
      ¬ SmoothAt p (v (e k) (E.inv y)) := by
    let x := v (e k) (E.inv y)
    have hx : c x = v (e' i) y := by
      change (E.inv ≫ v (e (j.succAbove i)) ≫ c) y = _
      rw [← hE, Iso.inv_hom_id_assoc]
    by_cases he : c x = z
    · have hm : x ∈ (e k).val := by
        rw [← componentRange]
        exact ⟨actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e k))
          (E.inv y), rfl⟩
      have hn := actualDistinctCurveComponents_inter_subset_singular p e k j
        (Fin.succAbove_ne j i) (show x ∈ (e k).val ∩ (e j).val from ⟨hm, (hFibre x).mp he⟩)
      rw [actualNodalSingularι_range] at hn
      exact hn
    · intro h
      have h₀ : SmoothAt (U.ι ≫ p) (⟨x, he⟩ : U) := smoothAt_openImmersion p U.ι h
      have h₁ : SmoothAt q (c x) := smoothAt_open_image (U.ι ≫ p) q (U.ι ≫ c)
        (by rw [Category.assoc, hc]) h₀
      exact hs (hx ▸ h₁)
  let L := actualUnmarkedBranchEquivNonSmooth p e k hP hX
  let R := actualUnmarkedBranchEquivNonSmooth q e' i hQ hY
  let D := actualNormalizedComponentSpecialDivisor p e (noMarks K X) k (fun i => Fin.elim0 i)
  let _ : Finite ↥D := actualNormalizedComponentSpecialDivisor_finite p e (noMarks K X) k
    (fun i => Fin.elim0 i) hP hX
  let _ : Finite ↥(originalNormalizedSpecialPoints p e (noMarks K X) k) :=
    Finite.of_injective (actualNormalizedComponentSpecialDivisor_pointEquiv p e (noMarks K X) k
      (fun i => Fin.elim0 i) hP hX).symm (Equiv.injective _)
  let f : ↥(originalNormalizedSpecialPoints q e' (noMarks K Y) i) →
      ↥(originalNormalizedSpecialPoints p e (noMarks K X) k) :=
    fun a => L.symm ⟨E.inv (R a).val, lift _ (R a).property⟩
  apply Nat.card_le_card_of_injective f
  intro a b h
  exact R.injective (Subtype.ext (E.inv.homeomorph.injective
    (congrArg Subtype.val (L.symm.injective h))))

variable [ConnectedSpace ↥X] [ConnectedSpace ↥Y]

set_option maxHeartbeats 4200000 in
-- Subtract the two conductor formulas and the two sums of branch counts.
/-- A component contracted between two curves of the same genus cannot satisfy
the strict numerical inequality for unmarked stability. -/
theorem actualContractedComponent_degree_le_two
    (hP : AtWorstNodal p) (hQ : AtWorstNodal q)
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1)
    (c : X ⟶ Y) (hc : c ≫ q = p) (z : Y) (hz : IsClosed ({z} : Set Y))
    (hFibre : ∀ x, c x = z ↔ x ∈ (e j).val)
    (hOpen : IsIso (c ∣_ (⟨{z}ᶜ, hz.isOpen_compl⟩ : Y.Opens)))
    (hGenus : Module.finrank K (nativeStructureCohomology p 1) =
      Module.finrank K (nativeStructureCohomology q 1)) :
    2 * Module.finrank K (nativeStructureCohomology (actualNormalizedComponentGround p e j) 1) +
      Nat.card (originalNormalizedSpecialPoints p e (noMarks K X) j) ≤ 2 := by
  obtain ⟨d, E, hE⟩ := retained p q e j hP hQ c hc z hz hFibre hOpen
  let G (i : Fin (n + 1 + 1)) :=
    Module.finrank K (nativeStructureCohomology (actualNormalizedComponentGround p e i) 1)
  let H (i : Fin (n + 1)) :=
    Module.finrank K (nativeStructureCohomology (actualNormalizedComponentGround q d i) 1)
  let A (i : Fin (n + 1 + 1)) := Nat.card (originalNormalizedSpecialPoints p e (noMarks K X) i)
  let B (i : Fin (n + 1)) := Nat.card (originalNormalizedSpecialPoints q d (noMarks K Y) i)
  have hSame (i : Fin (n + 1)) : G (j.succAbove i) = H i := by
    have h : (E i).hom ≫ v (d i) ≫ q = v (e (j.succAbove i)) ≫ p := by
      rw [← Category.assoc, hE i, Category.assoc, hc]
    have h' : (E i).hom ≫ actualNormalizedComponentGround q d i =
        actualNormalizedComponentGround p e (j.succAbove i) := by
      simpa only [v, Category.assoc, actualNormalizedComponentGround] using h
    exact (nativeStructureCohomologyIso (actualNormalizedComponentGround p e (j.succAbove i))
      (actualNormalizedComponentGround q d i) (E i) h' 1).finrank_eq.symm
  have hG : ∑ i, G (j.succAbove i) = ∑ i, H i :=
    Finset.sum_congr rfl fun i _ => hSame i
  have hB : ∑ i, B i ≤ ∑ i, A (j.succAbove i) := by
    exact Finset.sum_le_sum fun i _ =>
      actualRetainedNormalizedBranch_card_le p q e j d hP hQ hX hY c hc z hz hFibre hOpen
        i (E i) (hE i)
  have hp := actualNodalConductor_nativeGenusFormula p e hP hX
  have hq := actualNodalConductor_nativeGenusFormula q d hQ hY
  have ha := actualUnmarkedNormalizedBranchTotal p e (noMarks K X) hP hX
  have hb := actualUnmarkedNormalizedBranchTotal q d (noMarks K Y) hQ hY
  change Module.finrank K (nativeStructureCohomology p 1) + (n + 1 + 1) =
    (∑ i, G i) + Nat.card ↥(actualNodalSingularScheme p) + 1 at hp
  change Module.finrank K (nativeStructureCohomology q 1) + (n + 1) =
    (∑ i, H i) + Nat.card ↥(actualNodalSingularScheme q) + 1 at hq
  change ∑ i, A i = 2 * Nat.card ↥(actualNodalSingularScheme p) at ha
  change ∑ i, B i = 2 * Nat.card ↥(actualNodalSingularScheme q) at hb
  rw [Fin.sum_univ_succAbove G j, hG, hGenus] at hp
  rw [Fin.sum_univ_succAbove A j] at ha
  change 2 * G j + A j ≤ 2
  omega

set_option maxHeartbeats 3600000 in
-- The complement has a retained generic point, giving at least two source components.
/-- A map contracting a component and invertible elsewhere, between nodal curves
of the same genus greater than one, excludes finite unmarked automorphisms. -/
theorem actualContractedComponent_not_finite_unmarked
    (hP : AtWorstNodal p) (hQ : AtWorstNodal q)
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1)
    (c : X ⟶ Y) (hc : c ≫ q = p) (z : Y) (hz : IsClosed ({z} : Set Y))
    (hFibre : c ⁻¹' ({z} : Set Y) ∈ irreducibleComponents X)
    (hOpen : IsIso (c ∣_ (⟨{z}ᶜ, hz.isOpen_compl⟩ : Y.Opens)))
    {g : ℕ} (hg : 2 < 2 * g)
    (hgp : Module.finrank K (nativeStructureCohomology p 1) = g)
    (hgq : Module.finrank K (nativeStructureCohomology q 1) = g) :
    ¬ Finite (MarkedFamilyIso p p (noMarks K X) (noMarks K X)) := by
  intro hFin
  let W : Y.Opens := ⟨{z}ᶜ, hz.isOpen_compl⟩
  let _ : IsIso (c ∣_ W) := hOpen
  let D : IrreducibleComponent Y :=
    ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents _⟩
  let y := genericPoints.ofComponent D
  have hy : y.val ∈ W := actualNodalGenericPoints_avoid_closed q hQ z hz y
  let x := inv (c ∣_ W) ⟨y.val, hy⟩
  let A : IrreducibleComponent X := ⟨_, hFibre⟩
  let B : IrreducibleComponent X := ⟨irreducibleComponent x.val,
    irreducibleComponent_mem_irreducibleComponents _⟩
  have hne : A ≠ B := by
    intro h
    have hx : x.val ∈ A.val := h.symm ▸ (show x.val ∈ B.val from mem_irreducibleComponent)
    exact x.property hx
  let _ : Fintype (IrreducibleComponent X) :=
    (finite_irreducibleComponents_of_isNoetherian (X := X)).fintype
  let m := Fintype.card (IrreducibleComponent X)
  have hm : 1 < m := Fintype.one_lt_card_iff.mpr ⟨A, B, hne⟩
  let n := m - 2
  have hn : n + 1 + 1 = m := by unfold n; omega
  let e : Fin (n + 1 + 1) ≃ IrreducibleComponent X :=
    (finCongr hn).trans (Fintype.equivFin _).symm
  let j := e.symm A
  have he : e j = A := e.apply_symm_apply _
  have hf (a : X) : c a = z ↔ a ∈ (e j).val := by rw [he]; rfl
  have hle := actualContractedComponent_degree_le_two p q e j hP hQ hX hY c hc z hz hf hOpen
    (hgp.trans hgq.symm)
  have hlt := actualNodalMarkedNumericalStability_of_finiteMarkedAutomorphisms p e
    (noMarks K X) (fun i => Fin.elim0 i) hP hX hg hgp hFin j
  exact hle.not_gt hlt

end WP.AlgebraicGeometry.MarkedCurves
