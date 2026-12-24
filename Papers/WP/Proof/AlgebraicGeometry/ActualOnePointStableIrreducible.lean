import Papers.WP.Proof.AlgebraicGeometry.ActualNodalConductorGenusFormula
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointNormalizedSpecialCount
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointStableComponentCount

/-! The Original genus-one stable curve is integral, with at most one node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 2400000 in
-- Both numerical formulas compare the same original normalized components.
/-- The original genus-one stable curve with one smooth marking is
integral. Its actual normalization has genus one in the smooth case
and genus zero in the single-node case. -/
theorem actualOnePointStable_integral_and_normalizedGenus
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
    [IsReduced X] [IsNoetherian X] [ConnectedSpace ↥X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] {n : ℕ}
    (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (s : Fin 1 → (Spec (CommRingCat.of K) ⟶ X)) (hs : ∀ k, s k ≫ q = 𝟙 _)
    [Finite (MarkedFamilyIso q q s s)]
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (hSmooth : SmoothAt q (s 0 (IsLocalRing.closedPoint K)))
    (hGenus : Module.finrank K (nativeStructureCohomology q 1) = 1) :
    IsIntegral X ∧ n = 0 ∧
      ((Module.finrank K (nativeStructureCohomology (actualNormalizedComponentGround q e 0) 1) = 1 ∧
          ∀ x : X, SmoothAt q x) ∨
       (Module.finrank K (nativeStructureCohomology (actualNormalizedComponentGround q e 0) 1) = 0 ∧
          Nat.card ↥(actualNodalSingularScheme q) = 1)) := by
  classical
  let g (j : Fin (n + 1)) :=
    Module.finrank K (nativeStructureCohomology (actualNormalizedComponentGround q e j) 1)
  let d := Nat.card ↥(actualNodalSingularScheme q)
  let l (j : Fin (n + 1)) := Nat.card ↥(actualNormalizedComponentSpecialDivisor q e s j hs)
  let specialTotal (t : Fin 1 → (Spec (CommRingCat.of K) ⟶ X))
      (ht : ∀ k, t k ≫ q = 𝟙 _) : ℕ :=
    ∑ j, Nat.card ↥(actualNormalizedComponentSpecialDivisor q e t j ht)
  have hTransport (t : Fin 1 → (Spec (CommRingCat.of K) ⟶ X))
      (ht : ∀ k, t k ≫ q = 𝟙 _) (h : t = s) : specialTotal t ht = specialTotal s hs := by
    subst t
    rfl
  have hS : (fun _ : Fin 1 => s 0) = s := by
    funext k
    rw [Fin.eq_zero k]
  have hCount : specialTotal (fun _ => s 0) (fun _ => hs 0) = 2 * d + 1 :=
    actualOnePointNormalizedSpecialCount q e (s 0) (hs 0) hNodal hSmooth hDim
  have hSpecial : (∑ j, l j) = 2 * d + 1 := by
    change specialTotal s hs = _
    exact (hTransport _ _ hS).symm.trans hCount
  have hFormula : (∑ j, g j) + d = n + 1 := by
    have h := actualNodalConductor_nativeGenusFormula q e hNodal hDim
    change Module.finrank K (nativeStructureCohomology q 1) + (n + 1) =
      (∑ j, g j) + d + 1 at h
    rw [hGenus] at h
    omega
  have hStable (j : Fin (n + 1)) : 3 ≤ 2 * g j + l j := by
    have h := actualNormalizedStableLogarithmicDegreeBound q e s j hNodal hDim hs
      (by decide : 2 < 2 * 1 + 1) hGenus
    exact h
  obtain ⟨c, hc, hCases⟩ := onePointStable_normalizedComponentCount g l d
    (by simpa only [Fintype.card_fin] using hFormula) hSpecial hStable
  let : Unique (Fin (n + 1)) := ⟨⟨c⟩, hc⟩
  have hCard : Fintype.card (Fin (n + 1)) = 1 := Fintype.card_unique
  rw [Fintype.card_fin] at hCard
  have hn : n = 0 := by omega
  have only (j : Fin (n + 1)) : j = 0 := by
    exact (hc j).trans (hc 0).symm
  have hComponents : irreducibleComponents X = {(e 0).val} := by
    ext Z
    constructor
    · intro hZ
      obtain ⟨j, hj⟩ := e.surjective ⟨Z, hZ⟩
      exact Set.mem_singleton_iff.mpr
        (congrArg Subtype.val ((congrArg e (only j)).symm.trans hj)).symm
    · intro hz
      rw [Set.mem_singleton_iff.mp hz]
      exact (e 0).property
  have hUniv : (e 0).val = Set.univ := calc
    _ = ⋃₀ ({(e 0).val} : Set (Set X)) := by rw [Set.sUnion_singleton]
    _ = ⋃₀ irreducibleComponents X := congrArg Set.sUnion hComponents.symm
    _ = Set.univ := sUnion_irreducibleComponents
  have hIrr : IsIrreducible (Set.univ : Set X) := hUniv ▸ (e 0).property.1
  let : IrreducibleSpace X := (irreducibleSpace_def X).mpr hIrr
  refine ⟨isIntegral_of_irreducibleSpace_of_isReduced X, hn, ?_⟩
  rw [only c] at hCases
  rcases hCases with h | h
  · refine Or.inl ⟨h.1, fun x => ?_⟩
    let S := actualNodalSingularScheme q
    let : Finite ↥S := actualNodalSingularScheme_finite q hNodal hDim
    let : Fintype S := Fintype.ofFinite S
    have hEmpty : IsEmpty ↥S := Fintype.card_eq_zero_iff.mp
      ((Nat.card_eq_fintype_card (α := S)).symm.trans h.2)
    by_contra hNot
    have hx : x ∈ Set.range (actualNodalSingularι q) := by rwa [actualNodalSingularι_range]
    obtain ⟨y, _⟩ := hx
    exact hEmpty.false y
  · exact Or.inr h

end WP.AlgebraicGeometry.MarkedCurves
