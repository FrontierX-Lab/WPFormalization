import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTorusReferenceDescent
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPartialCutPantsInduction

/-! Every original complexity-one reference change lifts to a finite
sequence of exact physical A/S moves in its actual omitted chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.MarkedReference

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "m" => pantsDimension g n

/-- If the original spectators agree, the remaining cuff changes along
a finite actual A/S path with the same spectators. -/
theorem actual_reference_pants_paths_with_fixed_spectators
    (D E : ReferencePants R P g) (i : Fin m)
    (hSpect : ∀ j, j ≠ i → curveTrace (D.axis j) = curveTrace (E.axis j)) :
    Relation.ReflTransGen (OriginalGeometricPantsMove l) D E := by
  classical
  let b := originalReferenceCuffCurve E i
  have hAvoid (j : Fin m) (hj : j ≠ i) : Disjoint (curveTrace b.val) (curveTrace (D.axis j)) := by
    rw [hSpect j hj]
    exact E.disjoint i j hj.symm
  have hPath : ∃ J : ReferencePants R P g,
      Relation.ReflTransGen (OriginalGeometricPantsMove l) D J ∧
      curveTrace (J.axis i) = curveTrace b.val ∧
      ∀ j, j ≠ i → J.axis j = D.axis j := by
    by_cases hNonloop : OriginalNativeCuffNonloop l D i
    · exact actual_four_ended_reference_pants_paths_to_target l D i hNonloop b hAvoid
    · exact actual_torus_reference_pants_paths_to_target l D i hNonloop b hAvoid
  obtain ⟨J,hToTarget,hCuff,hKeep⟩ := hPath
  apply hToTarget.tail
  refine .reorder (Equiv.refl _) fun j => ?_
  by_cases hj : j = i
  · subst j
    exact hCuff.symm
  · exact (hSpect j hj).symm.trans ((congrArg curveTrace (hKeep j hj)).symm)

/-- The original once-ended torus and four-ended sphere are the rank-one
base of reference-pants path connectivity. -/
theorem actual_rank_one_reference_pants_paths
    (hRank : m = 1) (D E : ReferencePants R P g) :
    Relation.ReflTransGen (OriginalGeometricPantsMove l) D E := by
  let i : Fin m := ⟨0,by omega⟩
  refine actual_reference_pants_paths_with_fixed_spectators l D E i ?_
  intro j hj
  exfalso
  apply hj
  apply Fin.ext
  have h := j.isLt
  change j.val = 0
  omega


/-- When there are no original cuffs, the reference change is solely a
change of the given representatives of the empty cut. -/
theorem actual_rank_zero_reference_pants_paths
    (hRank : m = 0) (D E : ReferencePants R P g) :
    Relation.ReflTransGen (OriginalGeometricPantsMove l) D E := by
  apply Relation.ReflTransGen.single
  exact .reorder (Equiv.refl _) (fun i => (Nat.not_lt_zero i.val (hRank ▸ i.isLt)).elim)

private theorem original_reference_trace_labels_injective (D : ReferencePants R P g) :
    Function.Injective (fun i => curveTrace (D.axis i)) := by
  intro i j he
  by_contra hij
  let x := projection R.val ((D.axis i).axis 0)
  have hx : x ∈ curveTrace (D.axis i) := mem_image_of_mem _ (mem_range_self _)
  change curveTrace (D.axis i) = curveTrace (D.axis j) at he
  exact Set.disjoint_left.mp (D.disjoint i j hij) hx (he ▸ hx)

private theorem original_reference_unique_omitted_cuff
    (D : ReferencePants R P g) (A : Finset (Set (OrbitSurface R.val)))
    (hCard : A.card + 1 = m) (hSub : A ⊆ originalPantsCurveTraces D) :
    ∃ i : Fin m, curveTrace (D.axis i) ∉ A ∧
      ∀ j, j ≠ i → curveTrace (D.axis j) ∈ A := by
  classical
  let B := originalPantsCurveTraces D \ A
  have hB : B.card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hSub
    rw [originalPantsCurveTraces_card] at h
    dsimp only [B]
    omega
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hB
  have haB : a ∈ B := ha.symm ▸ Finset.mem_singleton_self _
  have haD := (Finset.mem_sdiff.mp haB).1
  obtain ⟨i,hi⟩ := (mem_originalPantsCurveTraces D a).mp haD
  refine ⟨i,fun h => (Finset.mem_sdiff.mp haB).2 (hi ▸ h),?_⟩
  intro j hj
  by_contra hh
  have hjB : curveTrace (D.axis j) ∈ B :=
    Finset.mem_sdiff.mpr ⟨(mem_originalPantsCurveTraces D _).mpr ⟨j,rfl⟩,hh⟩
  rw [ha] at hjB
  exact hj (original_reference_trace_labels_injective D
    ((Finset.mem_singleton.mp hjB).trans hi.symm))

/-- When the retained unordered partial cut has one fewer cuff than
the full references, both refinements are connected by actual A/S moves.
The retained cuffs can occur at different positions in the two references. -/
theorem actual_reference_pants_paths_over_rank_one_partial_cut
    (A : Finset (Set (OrbitSurface R.val))) (D E : ReferencePants R P g)
    (hCard : A.card + 1 = m) (hD : A ⊆ originalPantsCurveTraces D)
    (hE : A ⊆ originalPantsCurveTraces E) :
    Relation.ReflTransGen (OriginalGeometricPantsMove l) D E := by
  classical
  obtain ⟨i,_,hKeepD⟩ := original_reference_unique_omitted_cuff D A hCard hD
  obtain ⟨j,hj,_⟩ := original_reference_unique_omitted_cuff E A hCard hE
  let a := originalReferenceCuffCurve E j
  have hAvoid (k : Fin m) (hk : k ≠ i) : Disjoint (curveTrace a.val) (curveTrace (D.axis k)) := by
    obtain ⟨r,hr⟩ := (mem_originalPantsCurveTraces E _).mp (hE (hKeepD k hk))
    have hNe : j ≠ r := by
      intro he
      apply hj
      rw [he,hr]
      exact hKeepD k hk
    exact hr ▸ E.disjoint j r hNe
  obtain ⟨J,hNew,hKeep⟩ := exists_actual_reference_replacing_cuff_retaining_all_others l D i a
    hAvoid
  have hToJ := actual_reference_pants_paths_with_fixed_spectators l D J i
    (fun k hk => (congrArg curveTrace (hKeep k hk)).symm)
  have hSub : originalPantsCurveTraces J ⊆ originalPantsCurveTraces E := by
    intro x hx
    obtain ⟨k,hk⟩ := (mem_originalPantsCurveTraces J x).mp hx
    by_cases he : k = i
    · subst k
      exact (mem_originalPantsCurveTraces E x).mpr ⟨j,(congrArg curveTrace hNew).symm.trans hk⟩
    · exact hE ((congrArg curveTrace (hKeep k he)).symm.trans hk ▸ hKeepD k he)
  have hSame := Finset.eq_of_subset_of_card_le hSub
    (by rw [originalPantsCurveTraces_card,originalPantsCurveTraces_card])
  have hMatch (k : Fin m) : ∃ r : Fin m, curveTrace (E.axis k) = curveTrace (J.axis r) := by
    have hK := (mem_originalPantsCurveTraces E _).mpr ⟨k,rfl⟩
    obtain ⟨r,hr⟩ := (mem_originalPantsCurveTraces J _).mp (hSame.symm ▸ hK)
    exact ⟨r,hr.symm⟩
  choose f hf using hMatch
  have hInj : Function.Injective f := fun x y he => original_reference_trace_labels_injective E
    ((hf x).trans (he ▸ (hf y).symm))
  let σ : Equiv.Perm (Fin m) :=
    Equiv.ofBijective f ⟨hInj,Finite.injective_iff_surjective.mp hInj⟩
  exact hToJ.tail (.reorder σ hf)


end WP.V5.BoundaryRelabelProposal
