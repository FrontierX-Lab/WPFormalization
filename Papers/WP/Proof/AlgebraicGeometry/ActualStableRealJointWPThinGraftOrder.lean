import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftIntegral

/-! Place any two chosen zero cuffs first, preserving all remaining lengths. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function
open scoped ENNReal UpperHalfPlane

open WP.V5.Local.Statements

namespace Graft

variable {S : Fixed} {i j : Fin S.n} {T : List ℝ}

theorem order (hp : (List.ofFn S.L).Perm T) :
    ∃ e : Fin T.length ≃ Fin S.n, S.L ∘ e = T.get := by
  classical
  have hf (a : ℝ) : Fintype.card {k // T.get k = a} = Fintype.card {k // S.L k = a} := by
    have hh : (List.ofFn S.L).Perm (List.ofFn T.get) := by rwa [List.ofFn_get]
    have hc := (hh.symm.map (fun k => if k = a then (1 : ℕ) else 0)).sum_eq
    simpa only [Fintype.card_subtype,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
      Finset.sum_boole,Nat.cast_id] using hc
  let u (a : ℝ) := Fintype.equivOfCardEq (hf a)
  exact ⟨Equiv.ofFiberEquiv u,funext (Equiv.ofFiberEquiv_map u)⟩

abbrev secondSlot (T : List ℝ) := Fin.succ (0 : Fin (T.length + 1))

theorem arrange (hp : (List.ofFn S.L).Perm (0 :: 0 :: T)) (hi : S.L i = 0)
    (hj : S.L j = 0) (hne : j ≠ i) :
    ∃ e : Fin ((0 :: 0 :: T).length) ≃ Fin S.n,
      S.L ∘ e = (0 :: 0 :: T).get ∧ e 0 = i ∧ e (secondSlot T) = j := by
  obtain ⟨e,he⟩ := order hp
  let f := e.trans (Equiv.swap (e 0) i)
  have hf : S.L ∘ f = (0 :: 0 :: T).get := by
    refine Eq.trans ?_ he
    exact funext fun _ => Equiv.apply_swap_eq_self (v := S.L)
      ((congrFun he 0).trans hi.symm) _
  have hf₀ : f 0 = i := Equiv.swap_apply_left _ _
  have hn : f (secondSlot T) ≠ i := by
    rw [← hf₀]
    exact f.injective.ne (Fin.succ_ne_zero _)
  refine ⟨f.trans (Equiv.swap (f (secondSlot T)) j),Eq.trans ?_ hf,?_,Equiv.swap_apply_left _ _⟩
  · exact funext fun _ => Equiv.apply_swap_eq_self (v := S.L)
      ((congrFun hf (secondSlot T)).trans hj.symm) _
  rw [Equiv.trans_apply,hf₀,Equiv.swap_apply_of_ne_of_ne hn.symm hne.symm]



theorem boundary (hp : (List.ofFn S.L).Perm (0 :: 0 :: T)) (hi : S.L i = 0)
    (hj : S.L j = 0) (hne : j ≠ i) :
    ∃ B : BoundaryList S i (0 :: T), (B.get (Sweep.slot T)).val = j := by
  obtain ⟨e,he,hi',hj'⟩ := arrange hp hi hj hne
  have hd (k : Fin (T.length + 2)) : k ≠ 0 ↔ e k ≠ i := by
    rw [← hi',e.injective.ne_iff]
  let m : {k : Fin (T.length + 2) // k ≠ 0} ≃ {k : Fin S.n // k ≠ i} :=
    Equiv.subtypeEquiv e hd
  let f := ((indexAfter (0 :: T)).trans (allAfter (T.length+1))).trans m
  have hf (d : Other (0 :: T)) : S.L (f d).val = (0 :: T)[d.val]! := by
    rw [getElem!_pos (0 :: T) d.val (Finset.mem_range.mp d.property)]
    exact congrFun he (Fin.succ (indexAfter (0 :: T) d))
  exact ⟨⟨f,hf⟩,hj'⟩

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
