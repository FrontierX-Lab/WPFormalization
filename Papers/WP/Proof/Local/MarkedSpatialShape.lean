import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedWordConditional

/-! Decode the ordered arities and red marks together. The conditional
spatial law uses exactly this marked shape, retaining the leaf count. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

inductive MarkedSpatialShape where
  | node (mark : ℕ × ℕ) (children : Fin mark.1 → MarkedSpatialShape)

def MarkedSpatialShape.code : MarkedSpatialShape → List (ℕ × ℕ)
  | .node m q => ordinaryJoinMarkedWord m (fun i => (q i).code)

private theorem forest_complete (u : List (List ℕ))
    (h : ∀ v ∈ u, ReadsOffspringWord 1 v 0) :
    ReadsOffspringWord u.length u.flatten 0 := by
  induction u with
  | nil => exact .empty 0
  | cons v vs ih =>
    have hh := (h v List.mem_cons_self).addPending vs.length
    rw [Nat.add_comm 1,Nat.zero_add] at hh
    exact hh.append (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem MarkedSpatialShape.complete (s : MarkedSpatialShape) :
    ReadsProjectedOffspringWord Prod.fst 1 s.code 0 := by
  induction s with
  | node m q ih =>
    let u := List.ofFn fun i => (q i).code.map Prod.fst
    have hAll (v : List ℕ) (hv : v ∈ u) : ReadsOffspringWord 1 v 0 := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      exact ih i
    have h := forest_complete u hAll
    simp only [ReadsProjectedOffspringWord,code,ordinaryJoinMarkedWord,List.map_cons,
      List.map_flatten,List.map_ofFn,Function.comp_def]
    apply ReadsOffspringWord.step
    simpa only [u,List.length_ofFn,Nat.zero_add] using h

theorem MarkedSpatialShape.decode (w : List (ℕ × ℕ))
    (hw : ReadsProjectedOffspringWord Prod.fst 1 w 0) :
    ∃ s : MarkedSpatialShape, s.code = w := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    cases w with
    | nil =>
      have h : ReadsOffspringWord 1 [] 0 := hw
      have hh := ReadsOffspringWord.nil_iff.mp h
      omega
    | cons m tail =>
      have hRead : ReadsOffspringWord 1 (m.1 :: tail.map Prod.fst) 0 := hw
      obtain ⟨a,ha,hTail⟩ := ReadsOffspringWord.cons_iff.mp hRead
      have ha0 : a = 0 := by omega
      subst a
      rw [Nat.zero_add] at hTail
      have ht : ReadsProjectedOffspringWord Prod.fst m.1 tail 0 := hTail
      obtain ⟨forest,hLen,hFlat,hFor⟩ := ht.exists_forest
      let x (i : Fin m.1) := forest[i.val]'(by rw [hLen]; exact i.isLt)
      have hOfFn : List.ofFn x = forest := by
        apply List.ext_getElem
        · exact List.length_ofFn.trans hLen.symm
        · intro i hi hj
          rw [List.getElem_ofFn]
      have hChildren (i : Fin m.1) : ∃ s : MarkedSpatialShape, s.code = x i := by
        apply ih (x i) _ (hFor _ (List.getElem_mem _))
        have hLe : (x i).length ≤ tail.length := by
          rw [← hFlat,List.length_flatten]
          exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
            (List.mem_map_of_mem (List.getElem_mem _))
        change (x i).length < (m :: tail).length
        simp only [List.length_cons]
        omega
      choose q hq using hChildren
      refine ⟨.node m q,?_⟩
      simp only [code,ordinaryJoinMarkedWord,hq,hOfFn,hFlat]

theorem MarkedSpatialShape.mass (m : ℕ × ℕ) (q : Fin m.1 → MarkedSpatialShape) :
    originalOrdinaryMarkedWordLaw {(MarkedSpatialShape.node m q).code} =
      ordinaryMarkedOffspringWeight m * ∏ i, originalOrdinaryMarkedWordLaw {(q i).code} := by
  rw [originalOrdinaryMarkedWordLaw_atom _ (MarkedSpatialShape.node m q).complete]
  have h (i : Fin m.1) := originalOrdinaryMarkedWordLaw_atom _ (q i).complete
  simp_rw [h]
  rw [code,ordinaryJoinMarkedWord,List.map_cons,List.prod_cons,List.map_flatten,
    List.prod_flatten,← List.prod_ofFn]
  simp only [List.map_ofFn,Function.comp_def]

end WP.V5.Brownian.BC.OrdinaryOffspring
