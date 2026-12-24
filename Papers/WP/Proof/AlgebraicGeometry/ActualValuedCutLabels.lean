import Papers.WP.Proof.AlgebraicGeometry.ActualValuedCutDecorations

/-! Separating a stable rational tree along its attaching points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting

variable {K : Type} [Field K] {X Y Z T U : Scheme.{0}} {m n l : ℕ}
local notation "k" => Spec (CommRingCat.of K)


open WP.Geometry.ComponentStability WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.NonzeroProjectiveLine RationalTree SimpleGraph TopologicalSpace
open Scheme.IdealSheafData

local notation "C" => IrreducibleComponent X

/-- A partition into two ordered blocks, indexed in their input ordering
by an equivalence. -/
theorem blocks (P : Fin n → Prop) :
    ∃ (m l : ℕ) (e : Fin (m + l) ≃ Fin n),
      (∀ i, P (e (Fin.castAdd l i))) ∧ (∀ j, ¬P (e (Fin.natAdd m j))) := by
  classical
  let a := (Fintype.equivFin { j // P j }).symm
  let b := (Fintype.equivFin { j // ¬P j }).symm
  let e := finSumFinEquiv.symm.trans ((Equiv.sumCongr a b).trans (Equiv.sumCompl P))
  refine ⟨_,_,e,?_,?_⟩
  · intro i
    rw [show e = _ from rfl, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
    exact (a i).property
  intro j
  rw [show e = _ from rfl, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  exact (b j).property

abbrev first (e : Fin (m + l) ≃ Fin n) (i : Fin m) := e (Fin.castAdd l i)
abbrev second (e : Fin (m + l) ≃ Fin n) (i : Fin l) := e (Fin.natAdd m i)

variable {A : Set (IrreducibleComponent X)} {D E : IrreducibleComponent X}
    {x y : X} {z : Fin n → X}

theorem split_marks (h : Decorated A z) (h₂ : Binary X)
    (hd : Tip A D x) (he : Tip A E y) (hne : E ≠ D) :
    ∃ (m l : ℕ) (e : Fin (m + l) ≃ Fin n),
      2 ≤ m ∧ 2 ≤ l ∧
      (∀ i, z (first e i) ∈ D.val) ∧ (∀ j, z (second e j) ∉ D.val) ∧
      Function.Injective (Fin.snoc (z ∘ first e) x) ∧
      Decorated (remove A D) (Fin.snoc (z ∘ second e) x) := by
  obtain ⟨u,v,e,hu,hv⟩ := blocks (fun i => z i ∈ D.val)
  have ha (i : Fin n) (hi : z i ∈ D.val) : z i ∈ Set.range (z ∘ first e) := by
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i using Fin.addCases with
    | left i => exact ⟨i,rfl⟩
    | right j => exact (hv j hi).elim
  have hb (i : Fin n) (hi : z i ∉ D.val) : z i ∈ Set.range (z ∘ second e) := by
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i using Fin.addCases with
    | left i => exact (hi (hu i)).elim
    | right j => exact ⟨j,rfl⟩
  have hl : 2 ≤ v := he.count h (z ∘ second e) fun i hi =>
    hb i fun hi' => hne ((h.unique i).unique ⟨he.1,hi⟩ ⟨hd.1,hi'⟩)
  refine ⟨u,v,e,hd.count h _ ha,hl,hu,hv,?_,?_⟩
  · apply Fin.snoc_injective_iff.mpr
    constructor
    · exact h.injective.comp (e.injective.comp (Fin.castAdd_injective u v))
    rintro ⟨j,hj⟩
    exact h.not_mark hd ⟨_,hj⟩
  apply h.remaining hd h₂ _ (h.injective.comp (e.injective.comp (Fin.natAdd_injective v u)))
  intro t
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨⟨_,rfl⟩,hv j⟩
  rintro ⟨⟨i,rfl⟩,hi⟩
  exact hb i hi

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
