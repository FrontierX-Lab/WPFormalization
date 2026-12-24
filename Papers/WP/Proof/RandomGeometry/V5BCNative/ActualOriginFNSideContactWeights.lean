import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCompleteStripContraction

/-! The signed derivative contributions on each original side can be
placed on the actual finite wall-contact family. Every original dart
label contributes once and every absent contact has coefficient zero. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped BigOperators

namespace WP.V5.Brownian.BC

/-- Attach the signed readout of each distinct original dart to its true
wall contact. The actual contact sum equals the original readout list. -/
theorem actual_origin_fn_side_list_contact_weights
    {C : Type*} (contacts : Finset C) (L : List ℝ)
    (wall : Fin L.length → C) (hWall : Function.Injective wall)
    (hSupport : ∀ j, wall j ∈ contacts) :
    ∃ weight : C → ℝ,
      (∀ j, weight (wall j) = L.get j) ∧
      (∀ c ∉ range wall, weight c = 0) ∧
      (∑ c ∈ contacts, weight c) = L.sum := by
  classical
  let weight (c : C) := ∑ j ∈ Finset.univ.filter (fun j => wall j = c), L.get j
  refine ⟨weight,?_,?_,?_⟩
  · intro j
    have he : Finset.univ.filter (fun k => wall k = wall j) = {j} := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,hWall.eq_iff]
    dsimp only [weight]
    rw [he,Finset.sum_singleton]
  · intro c hc
    have he : (Finset.univ : Finset (Fin L.length)).filter (fun j => wall j = c) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact hc ⟨j,(Finset.mem_filter.mp hj).2⟩
    dsimp only [weight]
    rw [he,Finset.sum_empty]
  · calc
      _ = ∑ j : Fin L.length, L.get j :=
        Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := contacts)
          (g := wall) (fun j _ => hSupport j) (fun j => L.get j)
      _ = L.sum := by
        rw [←List.sum_ofFn,List.ofFn_get]

end WP.V5.Brownian.BC
