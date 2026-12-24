import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOneExceptional
import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroCurveNormalizationClassification
import Papers.WP.Proof.Geometry.Node.ActualProjectiveLineThreePointNormalization

/-! Intrinsic coordinates on the exceptional component of a one-mark deletion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {g m n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g (m + 1))
    (e : Fin (n + 1) ≃ IrreducibleComponent F.prestable.curve)
    (k : Fin (m + 1)) (j : Fin (n + 1))

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev s := F.prestable.marks
private abbrev z := IsLocalRing.closedPoint K
private abbrev point := s F k z
private abbrev ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
private abbrev i := actualReducedCurveComponentι (e j)
private abbrev r := ν F e j ≫ i F e j ≫ q F

variable [IsProper (q F)] [IsReduced (X F)] [IsNoetherian (X F)]

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev μ := Sigma.ι (fun l => actualIntegralSchemeNormalization
  (actualReducedCurveComponent (e l))) j ≫ actualReducedCurveComponentNormalizationMap e
private abbrev B := originalNormalizedSpecialPoints (q F) e (s F) j
private abbrev A := originalNormalizedSpecialPoints (q F) e (s F ∘ k.succAbove) j

set_option maxHeartbeats 1600000 in
-- Compare both special-point sets on the same normalization using the original sections.
omit [IsAlgClosed K] in
private theorem orderExceptional (h : ActualForgetOneExceptional F e k j) :
    ∃ b : Fin 3 ≃ B F e j, (b 1).val ≫ ν F e j ≫ i F e j = s F k ∧
      ∀ a, (b a).val ∈ A F e k j ↔ a ≠ 1 := by
  classical
  have hA : (A F e k j).ncard = 2 := h.2.1
  have hB : (B F e j).ncard = 3 := h.2.2.1
  have hsub : A F e k j ⊆ B F e j := by
    rintro t ⟨ht, hw | ⟨a, ha⟩⟩
    · exact ⟨ht, Or.inl hw⟩
    · exact ⟨ht, Or.inr ⟨k.succAbove a, ha⟩⟩
  have hDiff : (B F e j \ A F e k j).ncard = 1 := by
    rw [Set.ncard_sdiff hsub (Set.finite_of_ncard_pos (by omega)), hA, hB]
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hDiff
  have hu' : u ∈ B F e j \ A F e k j := hu.symm ▸ Set.mem_singleton u
  let t : B F e j := ⟨u, hu'.1⟩
  let _ : Finite (B F e j) := (Nat.card_pos_iff.mp (by
    change 0 < (B F e j).ncard
    omega)).2
  let _ : Fintype (B F e j) := Fintype.ofFinite _
  let c : Fin 3 ≃ B F e j := (Fintype.equivFinOfCardEq
    (show Fintype.card (B F e j) = 3 by rw [← Nat.card_eq_fintype_card]; exact hB)).symm
  let b := (Equiv.swap 1 (c.symm t)).trans c
  have hb : b 1 = t := by simp [b]
  refine ⟨b, ?_, ?_⟩
  · rw [hb, ← show μ F e j = ν F e j ≫ i F e j from Sigma.ι_comp_desc _ _]
    obtain ⟨ht, hw | ⟨a, ha⟩⟩ := hu'.1
    · exact False.elim (hu'.2 ⟨ht, Or.inl hw⟩)
    · exact Fin.succAboveCases (α := fun l => u ≫ μ F e j = s F l → u ≫ μ F e j = s F k)
        k id (fun l hl => False.elim (hu'.2 ⟨ht, Or.inr ⟨l, hl⟩⟩)) a ha
  · intro a
    constructor
    · rintro ha rfl
      rw [hb] at ha
      exact hu'.2 ha
    · intro hne
      by_contra hna
      have hm : (b a).val ∈ B F e j \ A F e k j := ⟨(b a).property, hna⟩
      rw [hu] at hm
      exact hne (b.injective ((Subtype.ext (Set.mem_singleton_iff.mp hm) : b a = t).trans hb.symm))

set_option maxHeartbeats 2400000 in
-- Identify the geometric normalization and normalize the ordered three genuine points.
/-- The exceptional component has a unique projective coordinate for a
chosen ordering of its remaining special points. The dropped mark is at one. -/
theorem ActualForgetOneExceptional.line (h : ActualForgetOneExceptional F e k j)
    (hNodal : AtWorstNodal (q F)) :
    ∃ b : Fin 3 ≃ B F e j, (b 1).val ≫ ν F e j ≫ i F e j = s F k ∧
      (∀ a, (b a).val ∈ A F e k j ↔ a ≠ 1) ∧
      ∃! E : N F e j ≅ projectiveLine K, E.hom ≫ lineStructureMorphism K = r F e j ∧
        ∀ a, (b a).val ≫ E.hom = specialPoint K a := by
  obtain ⟨b, hb, ha⟩ := orderExceptional F e k j h
  refine ⟨b, hb, ha, ?_⟩
  let _ : IsFinite (ν F e j) := actualIntegralSchemeNormalizationMap_finite (i F e j ≫ q F)
  have hRange : Set.range (i F e j) ∈ irreducibleComponents (X F) := by
    rw [i, actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    exact (e j).property
  let _ : IsProper (r F e j) := inferInstanceAs (IsProper (ν F e j ≫ i F e j ≫ q F))
  have hN := actualIntegralCurveNormalization_dimension_eq_one (i F e j ≫ q F)
    (actualNodal_closedComponent_dimension_eq_one (q F) hNodal (i F e j) hRange)
  let _ : Module.Finite K (nativeStructureCohomology (r F e j) 1) :=
    actualProperIntegralCurve_nativeH1_finite (r F e j) hN
  have hZero : Subsingleton (nativeStructureCohomology (r F e j) 1) :=
    (Module.finrank_zero_iff (R := K)).mp h.1
  obtain ⟨U, hU⟩ :=
    exists_actualGenusZeroNodalClosedComponentNormalization_projectiveLineIso (q F) hNodal
      (i F e j) hRange hZero
  let p (a : Fin 3) := (b a).val ≫ U.hom
  have hp (a : Fin 3) : p a ≫ lineStructureMorphism K = 𝟙 _ := by
    change ((b a).val ≫ U.hom) ≫ _ = _
    rw [Category.assoc, hU, ← Category.assoc (ν F e j),
      ← show μ F e j = ν F e j ≫ i F e j from Sigma.ι_comp_desc _ _]
    exact (b a).property.1
  have hi : Function.Injective p :=
    fun _ _ he => b.injective (Subtype.ext ((cancel_mono U.hom).mp he))
  obtain ⟨V, ⟨hV, hv⟩, uniq⟩ :=
    original_projectiveLine_three_point_normalization K p hp hi
  refine ⟨U ≪≫ V, ⟨?_, ?_⟩, ?_⟩
  · change (U.hom ≫ V.hom) ≫ _ = _
    rw [Category.assoc, hV, hU]
  · intro a
    exact (Category.assoc _ _ _).symm.trans (hv a)
  · rintro W ⟨hW, hw⟩
    have he : U.symm ≪≫ W = V := by
      apply uniq
      constructor
      · change (U.inv ≫ W.hom) ≫ _ = _
        rw [Category.assoc, hW, show r F e j = _ from hU.symm, Iso.inv_hom_id_assoc]
      · intro a
        change ((b a).val ≫ U.hom) ≫ U.inv ≫ W.hom = _
        rw [Category.assoc, Iso.hom_inv_id_assoc, hw]
    rw [← he]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves
