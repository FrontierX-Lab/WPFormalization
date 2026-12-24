import Papers.WP.Proof.Topology.FiniteGraph.CWOpenCells

noncomputable section
open Set Metric Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

lemma edgeParameter_injective : Function.Injective edgeParameter := by
  intro s t h
  have h0 := congrArg (fun z : Fin 1 → ℝ => z 0) h
  apply Subtype.ext
  dsimp [edgeParameter] at h0
  linarith

lemma edgeParameter_mem_ball_iff (t : unitInterval) :
    edgeParameter t ∈ ball (0 : Fin 1 → ℝ) 1 ↔ t ∈ Ioo (0:unitInterval) 1 := by
  rw [mem_ball,dist_zero_right]
  change ‖fun _ : Fin 1 => 2*t.val-1‖ < 1 ↔ (0 < t.val ∧ t.val < 1)
  rw [pi_norm_const,Real.norm_eq_abs,abs_lt]
  constructor <;> rintro ⟨h0,h1⟩ <;> constructor <;> linarith

lemma edgeParameter_image_Ioo : edgeParameter '' Ioo (0:unitInterval) 1 =
    ball (0 : Fin 1 → ℝ) 1 := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (edgeParameter_mem_ball_iff t).mpr ht
  · intro hz
    have hz' : z ∈ Set.range edgeParameter := by
      rw [range_edgeParameter]
      exact ball_subset_closedBall hz
    obtain ⟨t,rfl⟩ := hz'
    exact ⟨t,(edgeParameter_mem_ball_iff t).mp hz,rfl⟩

lemma edgePath_image_Ioo (e : Edge (X := X)) :
    edgePath e '' Ioo (0:unitInterval) 1 = openCell 1 e := by
  change (fun t => map 1 e (edgeParameter t)) '' _ = _
  rw [← image_image,edgeParameter_image_Ioo]
  rfl

lemma edgePath_injOn_Ioo (e : Edge (X := X)) : InjOn (edgePath e) (Ioo (0:unitInterval) 1) := by
  intro s hs t ht he
  apply edgeParameter_injective
  apply (map 1 e).injOn
  · rw [source_eq]
    exact (edgeParameter_mem_ball_iff s).mpr hs
  · rw [source_eq]
    exact (edgeParameter_mem_ball_iff t).mpr ht
  · exact he

lemma edgePath_zero_not_mem_openCell (e : Edge (X := X)) : edgePath e 0 ∉ openCell 1 e := by
  have hz : edgePath e 0 ∈ cellFrontier 1 e := by
    rw [(edgePath e).source,cellFrontier_one_eq]
    exact mem_image_of_mem _ (by simp)
  rw [← compl_openCell_inter_closedCell] at hz
  exact hz.1

lemma edgePath_one_not_mem_openCell (e : Edge (X := X)) : edgePath e 1 ∉ openCell 1 e := by
  have hz : edgePath e 1 ∈ cellFrontier 1 e := by
    rw [(edgePath e).target,cellFrontier_one_eq]
    exact mem_image_of_mem _ (by simp)
  rw [← compl_openCell_inter_closedCell] at hz
  exact hz.1

/-- Deleting the final endpoint makes a characteristic edge path injective,
including for a one-cell whose two attached endpoints are the same vertex. -/
lemma edgePath_injOn_Ico (e : Edge (X := X)) : InjOn (edgePath e) (Ico (0:unitInterval) 1) := by
  intro s hs t ht he
  by_cases hs0 : s = 0
  · subst s
    by_contra ht0
    have htp : t ∈ Ioo (0:unitInterval) 1 := ⟨lt_of_le_of_ne ht.1 ht0,ht.2⟩
    have heO : edgePath e t ∈ openCell 1 e := by
      rw [← edgePath_image_Ioo]
      exact mem_image_of_mem _ htp
    exact edgePath_zero_not_mem_openCell e (he.symm ▸ heO)
  · by_cases ht0 : t = 0
    · subst t
      have hsp : s ∈ Ioo (0:unitInterval) 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),hs.2⟩
      have heO : edgePath e s ∈ openCell 1 e := by
        rw [← edgePath_image_Ioo]
        exact mem_image_of_mem _ hsp
      exact (edgePath_zero_not_mem_openCell e (he ▸ heO)).elim
    · exact edgePath_injOn_Ioo e ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),hs.2⟩
        ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2⟩ he

end WP.Topology.FiniteGraphPI1
