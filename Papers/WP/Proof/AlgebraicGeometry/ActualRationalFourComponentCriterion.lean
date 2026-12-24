import Papers.WP.Proof.AlgebraicGeometry.ActualRationalComponentMarkChoice

/-! Stable choices of four of the original markings on rational fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineRigidity

namespace WP.AlgebraicGeometry.MarkedCurves.RationalTree

variable {K : Type} [Field K] {X : Scheme.{0}} {n : ℕ}
    {q : X ⟶ Spec (CommRingCat.of K)} {s : Fin n → (Spec (CommRingCat.of K) ⟶ X)}

theorem choose_four [Finite (IrreducibleComponent X)] [ConnectedSpace ↥X]
    (h : RationalComponentStable q s) (hn : 4 ≤ n) (hc : Nat.card (IrreducibleComponent X) ≤ 2) :
    ∃ i : Fin 4 ↪ Fin n, RationalComponentStable q (s ∘ i) := by
  classical
  let C := IrreducibleComponent X
  let : Fintype C := Fintype.ofFinite _
  choose l hl hp using fun Z => choose_component h Z
  let L := Finset.univ.biUnion l
  have hL : L.card ≤ 4 := by
    let r : ℕ := if Nat.card C ≤ 1 then 3 else 2
    have hs : (∑ Z, (l Z).card) ≤ ∑ _Z : C, r :=
      Finset.sum_le_sum (fun Z _ => hl Z)
    apply (Finset.card_biUnion_le.trans hs).trans
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    change Nat.card C ≤ 2 at hc
    unfold r
    split_ifs <;> omega
  obtain ⟨U, hU, _, hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ L) hL
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hn)
  let e := (Finset.equivFinOfCardEq hu).symm
  let i : Fin 4 ↪ Fin n := ⟨fun x => (e x).val, Subtype.val_injective.comp e.injective⟩
  refine ⟨i, fun Z hZ => hp ⟨Z, hZ⟩ i ?_⟩
  intro a ha
  have hm : a ∈ U := hU (Finset.mem_biUnion.mpr ⟨⟨Z, hZ⟩, Finset.mem_univ _, ha⟩)
  exact ⟨e.symm ⟨a, hm⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

variable [IsAlgClosed K] [IsReduced X] [ConnectedSpace ↥X]

theorem finite_of_component_stability (h : PrestableFieldFibre q 0)
    (ht : RationalComponentStable q s) (hs : ∀ i, s i ≫ q = 𝟙 _) :
    Finite (MarkedFamilyIso q q s s) := by
  have hp := h.proper
  have hid (e : MarkedFamilyIso q q s s) : e.iso.hom = 𝟙 _ := by
    let i := equalizer.ι e.iso.hom (𝟙 _)
    let : Surjective i := ⟨by
      intro x
      have hx : x ∈ ⋃₀ irreducibleComponents ↥X := by
        rw [sUnion_irreducibleComponents]
        exact Set.mem_univ _
      obtain ⟨Z, hZ, hz⟩ := hx
      obtain ⟨j, hr, he⟩ := component_fix h ht hs e ⟨Z, hZ⟩
      change Set.range j = Z at hr
      obtain ⟨z, rfl⟩ := hr.symm ▸ hz
      let a := equalizer.lift j (he.trans (Category.comp_id _).symm)
      refine ⟨a z, ?_⟩
      change (a ≫ i) z = _
      rw [show a ≫ i = j from equalizer.lift_ι _ _]⟩
    exact ext_of_isDominant_of_isSeparated q (e.hom_over.trans (Category.id_comp _).symm)
      i (equalizer.condition _ _)
  let : Subsingleton (MarkedFamilyIso q q s s) :=
    ⟨fun a b => MarkedFamilyIso.ext_iso (Iso.ext ((hid a).trans (hid b).symm))⟩
  infer_instance

theorem four_iff (h : PrestableFieldFibre q 0)
    (hs : ∀ i, s i ≫ q = 𝟙 _) [Finite (MarkedFamilyIso q q s s)] (hn : 4 ≤ n) :
    (∃ i : Fin 4 ↪ Fin n, Finite (MarkedFamilyIso q q (s ∘ i) (s ∘ i))) ↔
      Nat.card (IrreducibleComponent X) ≤ 2 := by
  have hj := actualGenusZero_closedComponent_exists_line q h
  constructor
  · rintro ⟨i, hi⟩
    have ht := actualField_rationalComponentStable_of_closedLineComponents q h (s ∘ i)
      (fun k => hs (i k)) hj
    have hc := (component_bound h ht).1
    omega
  intro hc
  have ht := actualField_rationalComponentStable_of_closedLineComponents q h s hs hj
  let : Finite (IrreducibleComponent X) :=
    (actual_prestable_fibre_finite_componentOverlaps h).1
  obtain ⟨i, hi⟩ := choose_four ht hn hc
  exact ⟨i, finite_of_component_stability h hi (fun k => hs (i k))⟩

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
