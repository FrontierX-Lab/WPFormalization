import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedPositive
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointNormalizedSpecialCount
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalConductorGenusFormula

/-! A one-mark deletion in the stable range cannot make every component exceptional. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.AlgebraicGeometry.CurveGenus

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {g m n : ℕ} (F : StableMarkedCurveFamily (pt K) g (m + 1))
    (e : Fin (n + 1) ≃ IrreducibleComponent F.prestable.curve) (k : Fin (m + 1))

variable [IsProper F.prestable.projection] [IsReduced F.prestable.curve]
    [IsNoetherian F.prestable.curve] [ConnectedSpace F.prestable.curve]

set_option maxHeartbeats 2000000 in
-- Count the selected marks on a sole exceptional component and apply the genus identity.
theorem other_component (hr : 2 < 2 * g + m) (hN : AtWorstNodal F.prestable.projection)
    (hD : topologicalKrullDim F.prestable.curve ≤ 1)
    (hg : Module.finrank K (nativeStructureCohomology F.prestable.projection 1) = g) :
    ∃ j, ¬ ActualForgetOneExceptional F e k j := by
  by_contra! h
  have unique (i j) : i = j := actualStableFieldMark_unique_component F e k
    (h i).2.2.2 (h j).2.2.2
  let j : Fin (n + 1) := 0
  have hn : n = 0 := by
    have a := congrArg Fin.val (unique (Fin.last n) 0)
    exact a
  have hall (x : F.prestable.curve) : x ∈ (e j).val := by
    have hx : x ∈ ⋃₀ irreducibleComponents F.prestable.curve := by
      rw [sUnion_irreducibleComponents]
      exact Set.mem_univ _
    obtain ⟨W,hW,hx'⟩ := hx
    obtain ⟨l,hl⟩ := e.surjective ⟨W,hW⟩
    rw [unique l j] at hl
    exact (congrArg Subtype.val hl).symm ▸ hx'
  have count {a : ℕ} (u : Fin a ↪ Fin (m + 1)) :
      Nat.card (originalNormalizedSpecialPoints F.prestable.projection e
        (F.prestable.marks ∘ u) j) =
        Nat.card (actualForgetOneBranches F e j) + a := by
    rw [actualSelectedNormalizedSpecialPointCount F e j u hN hD]
    let E : actualSelectedMarksOnComponent F e j u ≃ Fin a :=
      ⟨Subtype.val,fun l => ⟨l,hall _⟩,fun _ => rfl,fun _ => rfl⟩
    rw [Nat.card_congr E, Nat.card_fin]
  let u : Fin 1 ↪ Fin (m + 1) := ⟨fun _ => k,fun _ _ _ => Subsingleton.elim _ _⟩
  have one (f : Fin (n + 1) → ℕ) : (∑ l, f l) = f j :=
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun l _ h => (h (unique l j)).elim)
  have hc := actualOnePointNormalizedSpecialCount F.prestable.projection e
    (F.prestable.marks k) (F.prestable.section_eq k)
    hN (actualStableFieldMark_smoothAt F k) hD
  rw [one, Nat.card_congr (actualNormalizedComponentSpecialDivisor_pointEquiv
    F.prestable.projection e
    (fun _ : Fin 1 => F.prestable.marks k) j (fun _ => F.prestable.section_eq k) hN hD)] at hc
  have h₁ : Nat.card (actualForgetOneBranches F e j) + 1 =
      2 * Nat.card ↥(actualNodalSingularScheme F.prestable.projection) + 1 :=
    (count u).symm.trans hc
  have h₂ : Nat.card (actualForgetOneBranches F e j) + m = 2 :=
    (count k.succAboveEmb).symm.trans (h j).2.1
  have ht := actualNodalConductor_nativeGenusFormula F.prestable.projection e hN hD
  rw [hg,one] at ht
  have h₀ : Module.finrank K
      (nativeStructureCohomology (actualNormalizedComponentGround
        F.prestable.projection e j) 1) = 0 := (h j).1
  omega

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
