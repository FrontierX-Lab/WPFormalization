import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarOrbits.Path
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeGenus

/-! Finite recognition of properly nested cusp sides in a genuine three-
component two-edge cut. This uses full original cusp sets, not numeric tags. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.NestedPlanarRecognition
open WP.External WP.RandomGeometry WP.Critical Finset
open scoped Classical
variable {n:ℕ}(D:MulticurveCutData n 2)

lemma cusp_subset_of_vertex_subset {U V:Finset (Fin D.components)}(h:U⊆V):
    D.cuspSet U⊆D.cuspSet V:=by
  intro j hj
  exact Finset.mem_filter.mpr ⟨mem_univ _,h (Finset.mem_filter.mp hj).2⟩

lemma root_avoiding_subset_pair (v:Fin 3≃Fin D.components)
    (U:Finset (Fin D.components))(h0:v 0∉U):U⊆{v 1,v 2}:=by
  intro c hc
  obtain ⟨i,rfl⟩:=v.surjective c
  fin_cases i
  · exact (h0 hc).elim
  · simp
  · simp

lemma root_avoiding_side_forms (v:Fin 3≃Fin D.components)
    (U:Finset (Fin D.components))(hne:U.Nonempty)(h0:v 0∉U):
    U={v 1} ∨ U={v 2} ∨ U={v 1,v 2}:=by
  have hsub:=root_avoiding_subset_pair D v U h0
  by_cases h1:v 1∈U
  · by_cases h2:v 2∈U
    · exact Or.inr (Or.inr (Finset.Subset.antisymm hsub (by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro h1 h2)))
    · left
      apply Finset.Subset.antisymm
      · intro c hc
        rcases (show c=v 1 ∨c=v 2 by simpa using hsub hc) with h|h
        · simp [h]
        · exact (h2 (h ▸ hc)).elim
      · exact Finset.singleton_subset_iff.mpr h1
  · right;left
    obtain ⟨c,hc⟩:=hne
    have h2:v 2∈U:=by
      rcases (show c=v 1 ∨c=v 2 by simpa using hsub hc) with h|h
      · exact (h1 (h ▸ hc)).elim
      · exact h ▸ hc
    apply Finset.Subset.antisymm
    · intro c hc
      rcases (show c=v 1 ∨c=v 2 by simpa using hsub hc) with h|h
      · exact (h1 (h ▸ hc)).elim
      · simp [h]
    · exact Finset.singleton_subset_iff.mpr h2

/-- A nonempty cusp set inside a strictly larger cusp side forces the two
root-avoiding vertex sides to meet, and forbids containment in the reverse
direction. Every cusp is the actual original D.cuspVertex. -/
lemma strict_nested_side_constraints (U0 U1:Finset (Fin D.components))
    (hproper:D.cuspSet U1⊂D.cuspSet U0)(hne:(D.cuspSet U1).Nonempty):
    (U0∩U1).Nonempty ∧ ¬U0⊆U1:=by
  obtain ⟨j,hj⟩:=hne
  have hj0: j∈D.cuspSet U0:=(Finset.ssubset_iff_subset_ne.mp hproper).1 hj
  refine ⟨⟨D.cuspVertex j,Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj0).2,(Finset.mem_filter.mp hj).2⟩⟩,?_⟩
  intro hh
  exact (not_le_of_gt hproper) (cusp_subset_of_vertex_subset D hh)

/-- With precisely two nonroot vertices, proper nested cusp labels identify
outer=both vertices and inner=one vertex. This is proved, not a path field. -/
theorem strict_nested_sides_forms (v:Fin 3≃Fin D.components)
    (U0 U1:Finset (Fin D.components))
    (h0:U0.Nonempty)(h1:U1.Nonempty)(hr0:v 0∉U0)(hr1:v 0∉U1)
    (hproper:D.cuspSet U1⊂D.cuspSet U0)(hne:(D.cuspSet U1).Nonempty):
    U0={v 1,v 2} ∧ (U1={v 1} ∨ U1={v 2}):=by
  obtain ⟨hmeet,hnot⟩:=strict_nested_side_constraints D U0 U1 hproper hne
  rcases root_avoiding_side_forms D v U0 h0 hr0 with hU0|hU0|hU0
  · rw [hU0] at hmeet hnot
    obtain ⟨c,hc⟩:=hmeet
    have hc0:c=v 1:=(Finset.mem_singleton.mp (Finset.mem_inter.mp hc).1)
    exact (hnot (Finset.singleton_subset_iff.mpr (hc0 ▸ (Finset.mem_inter.mp hc).2))).elim
  · rw [hU0] at hmeet hnot
    obtain ⟨c,hc⟩:=hmeet
    have hc0:c=v 2:=(Finset.mem_singleton.mp (Finset.mem_inter.mp hc).1)
    exact (hnot (Finset.singleton_subset_iff.mpr (hc0 ▸ (Finset.mem_inter.mp hc).2))).elim
  · refine ⟨hU0,?_⟩
    rcases root_avoiding_side_forms D v U1 h1 hr1 with hU1|hU1|hU1
    · exact Or.inl hU1
    · exact Or.inr hU1
    · exact (hnot (by rw [hU0,hU1])).elim

end WP.V5.Stage1.NestedPlanarRecognition
