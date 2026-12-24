import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedMarksDiagonal
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableGeometricFibreStructure
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNumericalStabilizerFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointFieldIntegral

/-! Stability of irreducible curves with selected marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private def uniqueComponent (X : Scheme.{0}) [IrreducibleSpace X] :
    Fin (0 + 1) ≃ IrreducibleComponent X where
  toFun _ := ⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; exact Set.mem_singleton _⟩
  invFun _ := 0
  left_inv j := (Fin.eq_zero j).symm
  right_inv Z := by
    apply Subtype.ext
    obtain ⟨Z, hZ⟩ := Z
    change Z ∈ irreducibleComponents X at hZ
    rw [irreducibleComponents_eq_singleton] at hZ
    exact (Set.mem_singleton_iff.mp hZ).symm

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
    [IsNoetherian X] [IsReduced X] [IrreducibleSpace X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)

include hNodal hDim

set_option maxHeartbeats 1600000 in
-- Lift the actual marks to the normalization and compare with the finite special divisor.
/-- Three distinct ordered marks suffice for an irreducible nodal curve. -/
theorem finite_actualIrreducibleThreeMarkedAutomorphisms
    (s : Fin 3 → (Spec (CommRingCat.of K) ⟶ X)) (hs : ∀ k, s k ≫ q = 𝟙 _)
    (hi : Function.Injective s) : Finite (MarkedFamilyIso q q s s) := by
  let e := uniqueComponent X
  apply finite_actualNumericallyStableNodalMarkedAutomorphisms q e s hs hNodal hDim
  intro j
  let N (l : Fin (0 + 1)) := actualIntegralSchemeNormalization (actualReducedCurveComponent (e l))
  let a := Sigma.ι N j ≫ actualReducedCurveComponentNormalizationMap e
  let i := actualReducedCurveComponentι (e j)
  let v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
  have ha : a = v ≫ i := Sigma.ι_comp_desc _ _
  let : IsFinite v := actualIntegralSchemeNormalizationMap_finite (i ≫ q)
  let : Surjective v := actualIntegralSchemeNormalizationMap_surjective (i ≫ q)
  let : Surjective i := by
    refine ⟨Set.range_eq_univ.mp ?_⟩
    change Set.range (actualReducedCurveComponentι (e j)) = _
    rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    rfl
  let : IsFinite a := ha.symm ▸ inferInstanceAs (IsFinite (v ≫ i))
  let : Surjective a := ha.symm ▸ inferInstanceAs (Surjective (v ≫ i))
  choose u hu using fun k => actualFiniteSurjective_lift_fieldPoint a (s k)
  let lift (k : Fin 3) : originalNormalizedSpecialPoints q e s j :=
    ⟨u k, ⟨by
      change u k ≫ a ≫ q = 𝟙 _
      rw [← Category.assoc, hu, hs], Or.inr ⟨k, hu k⟩⟩⟩
  have hinj : Function.Injective lift := by
    intro k l h
    have h' : u k = u l := congrArg Subtype.val h
    apply hi
    rw [← hu, ← hu, h']
  let : Finite ↥(actualNormalizedComponentSpecialDivisor q e s j hs) :=
    actualNormalizedComponentSpecialDivisor_finite q e s j hs hNodal hDim
  let : Finite (originalNormalizedSpecialPoints q e s j) :=
    Finite.of_equiv _ (actualNormalizedComponentSpecialDivisor_pointEquiv q e s j hs hNodal hDim)
  have bound := Nat.card_le_card_of_injective lift hinj
  rw [Nat.card_fin] at bound
  exact lt_of_lt_of_le (show 2 < 3 by decide) (bound.trans (Nat.le_add_left _ _))

set_option maxHeartbeats 1600000 in
-- On one component the genus formula and branch count give the precise degree.
/-- One smooth mark suffices for an irreducible nodal curve of positive arithmetic genus,
including the rational nodal cubic. -/
theorem finite_actualIrreducibleOneMarkedAutomorphisms
    (s : Fin 1 → (Spec (CommRingCat.of K) ⟶ X)) (hs : ∀ k, s k ≫ q = 𝟙 _)
    (hSmooth : SmoothAt q (s 0 (IsLocalRing.closedPoint K)))
    (hGenus : 0 < Module.finrank K (nativeStructureCohomology q 1)) :
    Finite (MarkedFamilyIso q q s s) := by
  let e := uniqueComponent X
  let t : Fin 1 → (Spec (CommRingCat.of K) ⟶ X) := fun _ => s 0
  have ht (k : Fin 1) : t k ≫ q = 𝟙 _ := hs 0
  have hst : s = t := by
    funext k
    rw [Fin.eq_zero k]
  rw [hst]
  apply finite_actualNumericallyStableNodalMarkedAutomorphisms q e t ht hNodal hDim
  intro j
  let g (l : Fin (0 + 1)) :=
    Module.finrank K (nativeStructureCohomology (actualNormalizedComponentGround q e l) 1)
  let d := Nat.card ↥(actualNodalSingularScheme q)
  let b (l : Fin (0 + 1)) := Nat.card ↥(actualNormalizedComponentSpecialDivisor q e t l ht)
  have hTotal : (∑ l, b l) = 2 * d + 1 :=
    actualOnePointNormalizedSpecialCount q e (s 0) (hs 0) hNodal hSmooth hDim
  have hg : Module.finrank K (nativeStructureCohomology q 1) + 1 = (∑ l, g l) + d + 1 :=
    actualNodalConductor_nativeGenusFormula q e hNodal hDim
  have uniq (l : Fin (0 + 1)) : l = j := (Fin.eq_zero l).trans (Fin.eq_zero j).symm
  have one (f : Fin (0 + 1) → ℕ) : (∑ l, f l) = f j :=
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun l _ h => (h (uniq l)).elim)
  rw [one] at hTotal hg
  change 2 < 2 * g j + Nat.card (originalNormalizedSpecialPoints q e t j)
  rw [← Nat.card_congr (actualNormalizedComponentSpecialDivisor_pointEquiv q e t j ht hNodal hDim)]
  change 2 < 2 * g j + b j
  omega

end WP.AlgebraicGeometry.MarkedCurves
