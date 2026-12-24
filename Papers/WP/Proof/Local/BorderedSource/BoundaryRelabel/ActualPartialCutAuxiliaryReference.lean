import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPartialCutSingleHitPath

/-! Extend a retained original cut together with one compatible curve,
then read that enlarged partial cut and a genuinely omitted label in the
same full original reference. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "m" => pantsDimension g n

include l in
/-- A reference can retain both the original partial cut and the chosen
compatible curve, leaving another genuine label when two cuffs were free. -/
theorem exists_actual_auxiliary_reference_cut
    (A : Finset (Set (OrbitSurface R.val))) (D : ReferencePants R P g)
    (hD : A ⊆ originalPantsCurveTraces D) (hRank : A.card + 2 ≤ m)
    (a : ActualSimpleCurveApartFrom A) :
    ∃ (U : ReferencePants R P g) (k : ℕ) (ι : Fin k ↪ Fin m) (j : Fin k) (i : Fin m),
      insert (curveTrace a.val.val) A ⊆ originalPantsCurveTraces U ∧
      curveTrace (U.axis (ι j)) = curveTrace a.val.val ∧ i ∉ range ι ∧
      ∀ t, t ∈ range ι ↔ curveTrace (U.axis t) ∈ insert (curveTrace a.val.val) A := by
  classical
  let T := curveTrace a.val.val
  let S := insert T A
  have hNe : T ∉ A := by
    intro h
    have hx : projection R.val (a.val.val.axis 0) ∈ T := mem_image_of_mem _ (mem_range_self 0)
    exact Set.disjoint_left.mp (a.property T h) hx hx
  have hCard : S.card = A.card + 1 := Finset.card_insert_of_notMem hNe
  have hRep (x : Set (OrbitSurface R.val)) (hx : x ∈ S) :
      ∃ b : ActualSimpleOriginalCurve R.val, curveTrace b.val = x := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨a.val,rfl⟩
    · obtain ⟨i,hi⟩ := (mem_originalPantsCurveTraces D x).mp (hD hx)
      exact ⟨⟨D.axis i,D.simple i⟩,hi⟩
  have hDis : (↑S : Set (Set (OrbitSurface R.val))).Pairwise Disjoint := by
    intro x hx y hy hxy
    change x ∈ S at hx
    change y ∈ S at hy
    rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (hxy rfl).elim
    · exact a.property y hy
    · exact (a.property x hx).symm
    · obtain ⟨i,hi⟩ := (mem_originalPantsCurveTraces D x).mp (hD hx)
      obtain ⟨j,hj⟩ := (mem_originalPantsCurveTraces D y).mp (hD hy)
      exact hi ▸ hj ▸ D.disjoint i j (fun h => hxy (hi.symm.trans (h ▸ hj)))
  obtain ⟨U,hU⟩ := exists_actual_reference_pants_containing_traces l D S (by omega) hRep hDis
  let I := {i : Fin m // curveTrace (U.axis i) ∈ S}
  let k := Fintype.card I
  let q : I ≃ Fin k := Fintype.equivFin I
  let ι : Fin k ↪ Fin m := q.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hRange (i : Fin m) : i ∈ range ι ↔ curveTrace (U.axis i) ∈ S := by
    constructor
    · rintro ⟨j,rfl⟩
      exact (q.symm j).property
    · intro hi
      exact ⟨q ⟨i,hi⟩,congrArg Subtype.val (q.symm_apply_apply ⟨i,hi⟩)⟩
  have hInjective : Function.Injective (fun i : Fin m => curveTrace (U.axis i)) := by
    intro i j he
    by_contra h
    change curveTrace (U.axis i) = curveTrace (U.axis j) at he
    let x := projection R.val ((U.axis i).axis 0)
    have hx : x ∈ curveTrace (U.axis i) := mem_image_of_mem _ (mem_range_self 0)
    exact Set.disjoint_left.mp (U.disjoint i j h) hx (he ▸ hx)
  have hk : k = S.card := by
    let f : I → ↥S := fun i => ⟨curveTrace (U.axis i.val),i.property⟩
    have hf : Function.Bijective f := by
      refine ⟨fun i j h => Subtype.ext (hInjective (congrArg Subtype.val h)),?_⟩
      intro Y
      obtain ⟨i,hi⟩ := (mem_originalPantsCurveTraces U Y.val).mp (hU Y.property)
      exact ⟨⟨i,hi.symm ▸ Y.property⟩,Subtype.ext hi⟩
    exact (Fintype.card_congr (Equiv.ofBijective f hf)).trans (Fintype.card_coe S)
  have hOmit : ∃ i : Fin m, i ∉ range ι := by
    by_contra! h
    have hEq := Fintype.card_congr (Equiv.ofBijective ι ⟨ι.injective,h⟩)
    simp only [Fintype.card_fin] at hEq
    omega
  obtain ⟨i,hi⟩ := hOmit
  have hT : T ∈ S := Finset.mem_insert_self T A
  obtain ⟨j,hj⟩ := (mem_originalPantsCurveTraces U T).mp (hU hT)
  obtain ⟨v,rfl⟩ := (hRange j).mpr (hj.symm ▸ hT)
  exact ⟨U,k,ι,v,i,hU,hj,hi,hRange⟩

end WP.V5.BoundaryRelabelProposal
