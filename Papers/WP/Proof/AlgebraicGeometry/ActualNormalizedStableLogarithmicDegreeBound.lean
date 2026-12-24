import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentSpecialDivisor
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentExistsSpecialPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroStableNormalizedSpecialPoints

/-! For each original stable normalized component the native normalized
genus and the exact number of branches and marks satisfy the strict
numerical inequality in the logarithmic canonical degree formula. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] [PreconnectedSpace X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev normalizationMap :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
private abbrev inclusion := actualReducedCurveComponentι (e j)
private abbrev base := normalizationMap e j ≫ inclusion e j ≫ q
private abbrev componentι := Sigma.ι (fun k ↦ actualIntegralSchemeNormalization
  (actualReducedCurveComponent (e k))) j

set_option maxHeartbeats 1900000 in
-- Count the actual finite divisor while comparing the original native cohomology groups.
/-- On every genuine normalized component of an original stable field
curve one has (2 < 2g_{
m norm} + #D_{
m special}). Its genus and
its reduced divisor are the actual native ones on the same component. -/
theorem actualNormalizedStableLogarithmicDegreeBound
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (hMark : ∀ k, s k ≫ q = 𝟙 _) [Finite (MarkedFamilyIso q q s s)]
    {genus : ℕ} (hRange : 2 < 2 * genus + m)
    (hGenus : Module.finrank K (nativeStructureCohomology q 1) = genus) :
    2 < 2 * Module.finrank K (nativeStructureCohomology (base q e j) 1) +
      Nat.card ↥(actualNormalizedComponentSpecialDivisor q e s j hMark) := by
  let g := Module.finrank K (nativeStructureCohomology (base q e j) 1)
  let D := actualNormalizedComponentSpecialDivisor q e s j hMark
  change 2 < 2 * g + Nat.card ↥D
  let _ : Finite ↥D := actualNormalizedComponentSpecialDivisor_finite q e s j hMark hNodal hDim
  let E := actualNormalizedComponentSpecialDivisor_pointEquiv q e s j hMark hNodal hDim
  have hI : Set.range (inclusion e j) = (e j).val := by
    change Set.range (actualReducedCurveComponentι (e j)) = _
    rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    rfl
  have hIrr : Set.range (inclusion e j) ∈ irreducibleComponents X := hI.symm ▸ (e j).property
  have hModel := actualNodalClosedComponent_normalization q hNodal (inclusion e j) hIrr
  let _ : Module.Finite K (nativeStructureCohomology (base q e j) 1) := hModel.2.2.2.2.2.2.2
  by_cases hg : g = 0
  · have hZero : Subsingleton (nativeStructureCohomology (base q e j) 1) :=
      Module.finrank_zero_iff.mp hg
    obtain ⟨p, r, t, hp, hr, ht, hpr, hpt, hrt⟩ :=
      actualGenusZeroStableNormalizedComponent_exists_three_specialPoints q e s j hNodal hDim hMark
        hZero
    let a := E.symm ⟨p, hp⟩
    let b := E.symm ⟨r, hr⟩
    let c := E.symm ⟨t, ht⟩
    let _ : Fintype ↥D := Fintype.ofFinite _
    have hDistinct
        (v w : originalNormalizedSpecialPoints q e s j) (h : v.val ≠ w.val) :
        E.symm v ≠ E.symm w := fun hvw ↦ h (congrArg Subtype.val (E.symm.injective hvw))
    have hCard : 2 < Fintype.card ↥D :=
      Fintype.two_lt_card_iff.mpr ⟨a, b, c, hDistinct _ _ hpr, hDistinct _ _ hpt, hDistinct _ _ hrt⟩
    rwa [hg, mul_zero, zero_add, Nat.card_eq_fintype_card]
  · by_cases hg₁ : g = 1
    · have hProj : componentι e j ≫ actualReducedCurveComponentNormalizationMap e =
          normalizationMap e j ≫ inclusion e j := Sigma.ι_comp_desc _ _
      have hOne : Module.finrank K (nativeStructureCohomology
          ((componentι e j ≫ actualReducedCurveComponentNormalizationMap e) ≫ q) 1) = 1 := by
        rw [hProj, Category.assoc]
        exact hg₁
      obtain ⟨p, hp⟩ := originalNormalizedSpecialPoints_nonempty_of_genus_one q e s hNodal hDim j
        hMark hRange hGenus hOne
      let _ : Nonempty ↥D := ⟨E.symm ⟨p, hp⟩⟩
      have hCard : 0 < Nat.card ↥D := Nat.card_pos
      omega
    · omega

end WP.AlgebraicGeometry.MarkedCurves
