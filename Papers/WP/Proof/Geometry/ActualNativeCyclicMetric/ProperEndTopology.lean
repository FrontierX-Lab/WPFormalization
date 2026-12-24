import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ProperEnd

/-! A closed noncompact region with compact frontier contains a complete
coordinate end in each genuine cyclic model. -/

noncomputable section
set_option autoImplicit false
open Set

namespace WP.V5.Stage1.CyclicMetric

private theorem preconnected_subset_of_no_frontier {X : Type*} [TopologicalSpace X]
    {A D : Set X} (hA : IsClosed A) (hD : IsPreconnected D)
    (hFront : Disjoint D (frontier A)) (hMeet : (D ∩ A).Nonempty) : D ⊆ A := by
  have hSub : D ⊆ interior A ∪ Aᶜ := by
    intro z hz
    by_cases h : z ∈ A
    · refine Or.inl (by_contra fun ht => (disjoint_left.mp hFront hz) ?_)
      rw [hA.frontier_eq]
      exact ⟨h,ht⟩
    · exact Or.inr h
  have hDis : Disjoint (interior A) Aᶜ :=
    disjoint_left.mpr fun _ h₁ h₂ => h₂ (interior_subset h₁)
  obtain ⟨x,hx,hy⟩ := hMeet
  have hxI := (hSub hx).resolve_right (fun h => h hy)
  exact (hD.subset_left_of_subset_union isOpen_interior hA.isOpen_compl hDis hSub
    ⟨x,hx,hxI⟩).trans interior_subset

/-- Both genuine ends of the real-by-compact cylinder are seen by its
first coordinate. One of them lies wholly in the original region. -/
theorem compact_frontier_contains_cylinder_tail {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [PreconnectedSpace Y] {A : Set (ℝ × Y)} (hA : IsClosed A)
    (hFront : IsCompact (frontier A)) (hN : ¬ IsCompact A) :
    ∃ R : ℝ, 0 < R ∧ ((Ioi R ×ˢ (univ : Set Y)) ⊆ A ∨ (Iio (-R) ×ˢ (univ : Set Y)) ⊆ A) := by
  have hF := hFront.image (continuous_fst : Continuous (Prod.fst : ℝ × Y → ℝ))
  obtain ⟨u,hu⟩ := hF.bddAbove
  obtain ⟨l,hl⟩ := hF.bddBelow
  let R := max (|u| + 1) (|l| + 1)
  have hR : 0 < R := (by positivity : 0 < |u|+1).trans_le (le_max_left _ _)
  let K := Icc (-R) R ×ˢ (univ : Set Y)
  have hComp : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hFrontK : frontier A ⊆ K := by
    intro z hz
    have hm : z.1 ∈ Prod.fst '' frontier A := mem_image_of_mem _ hz
    have h1 := hu hm
    have h2 := hl hm
    have h3 := le_max_left (|u|+1) (|l|+1)
    have h4 := le_max_right (|u|+1) (|l|+1)
    exact ⟨⟨by linarith only [h2,h4,neg_abs_le l],by linarith only [h1,h3,le_abs_self u]⟩,mem_univ _⟩
  have hNon : ¬ A ⊆ K := fun h => hN (hComp.of_isClosed_subset hA h)
  obtain ⟨x,hx,hxK⟩ := not_subset.mp hNon
  have hOut : R < x.1 ∨ x.1 < -R := by
    have hNot : x.1 ∉ Icc (-R) R := fun h => hxK ⟨h,mem_univ _⟩
    simp only [mem_Icc,not_and_or,not_le] at hNot
    exact hNot.symm
  refine ⟨R,hR,?_⟩
  rcases hOut with hp | hn
  · left
    apply preconnected_subset_of_no_frontier hA
      ((convex_Ioi R).isPreconnected.prod isPreconnected_univ)
    · exact disjoint_left.mpr fun z hz hf => hz.1.not_ge (hFrontK hf).1.2
    · exact ⟨x,⟨hp,mem_univ _⟩,hx⟩
  · right
    apply preconnected_subset_of_no_frontier hA
      ((convex_Iio (-R)).isPreconnected.prod isPreconnected_univ)
    · exact disjoint_left.mpr fun z hz hf => hz.1.not_ge (hFrontK hf).1.1
    · exact ⟨x,⟨hn,mem_univ _⟩,hx⟩

/-- A closed noncompact region of the plane with compact frontier contains
a full coordinate halfplane. This formulation gives the needed exact
infinite Poincare area after the native slope/log-height chart. -/
theorem compact_frontier_contains_planar_halfplane {A : Set (ℝ × ℝ)} (hA : IsClosed A)
    (hFront : IsCompact (frontier A)) (hN : ¬ IsCompact A) :
    ∃ R : ℝ, 0 < R ∧
      ((Ioi R ×ˢ (univ : Set ℝ)) ⊆ A ∨ (Iio (-R) ×ˢ (univ : Set ℝ)) ⊆ A ∨
        ((univ : Set ℝ) ×ˢ Ioi R) ⊆ A ∨ ((univ : Set ℝ) ×ˢ Iio (-R)) ⊆ A) := by
  have hF := hFront.image (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  have hG := hFront.image (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
  obtain ⟨u,hu⟩ := hF.bddAbove
  obtain ⟨v,hv⟩ := hF.bddBelow
  obtain ⟨s,hs⟩ := hG.bddAbove
  obtain ⟨t,ht⟩ := hG.bddBelow
  let R := |u|+|v|+|s|+|t|+1
  have hR : 0 < R := by dsimp only [R]; positivity
  let K := Icc (-R) R ×ˢ Icc (-R) R
  have hComp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hFrontK : frontier A ⊆ K := by
    intro z hz
    have hm : z.1 ∈ Prod.fst '' frontier A := mem_image_of_mem _ hz
    have hn : z.2 ∈ Prod.snd '' frontier A := mem_image_of_mem _ hz
    have h₁ := hu hm
    have h₂ := hv hm
    have h₃ := hs hn
    have h₄ := ht hn
    have hU := le_abs_self u
    have hV := neg_abs_le v
    have hS := le_abs_self s
    have hT := neg_abs_le t
    dsimp only [K,R]
    exact ⟨⟨by linarith [abs_nonneg u,abs_nonneg s,abs_nonneg t],
              by linarith [abs_nonneg v,abs_nonneg s,abs_nonneg t]⟩,
      ⟨by linarith [abs_nonneg u,abs_nonneg v,abs_nonneg s],
       by linarith [abs_nonneg u,abs_nonneg v,abs_nonneg t]⟩⟩
  obtain ⟨x,hx,hxK⟩ := not_subset.mp (show ¬ A ⊆ K from fun h => hN (hComp.of_isClosed_subset hA h))
  have hOut : x.1 < -R ∨ R < x.1 ∨ x.2 < -R ∨ R < x.2 := by
    by_cases h : x.1 ∈ Icc (-R) R
    · have h' : x.2 ∉ Icc (-R) R := fun h' => hxK ⟨h,h'⟩
      simp only [mem_Icc,not_and_or,not_le] at h'
      exact Or.inr (Or.inr h')
    · simp only [mem_Icc,not_and_or,not_le] at h
      exact h.elim Or.inl (fun h' => Or.inr (Or.inl h'))
  refine ⟨R,hR,?_⟩
  rcases hOut with h₁ | h₂ | h₃ | h₄
  · exact Or.inr (Or.inl (preconnected_subset_of_no_frontier hA
      ((convex_Iio (-R)).isPreconnected.prod isPreconnected_univ)
      (disjoint_left.mpr fun z hz hf => hz.1.not_ge (hFrontK hf).1.1)
      ⟨x,⟨h₁,mem_univ _⟩,hx⟩))
  · exact Or.inl (preconnected_subset_of_no_frontier hA
      ((convex_Ioi R).isPreconnected.prod isPreconnected_univ)
      (disjoint_left.mpr fun z hz hf => hz.1.not_ge (hFrontK hf).1.2)
      ⟨x,⟨h₂,mem_univ _⟩,hx⟩)
  · exact Or.inr (Or.inr (Or.inr (preconnected_subset_of_no_frontier hA
      (isPreconnected_univ.prod (convex_Iio (-R)).isPreconnected)
      (disjoint_left.mpr fun z hz hf => hz.2.not_ge (hFrontK hf).2.1)
      ⟨x,⟨mem_univ _,h₃⟩,hx⟩)))
  · exact Or.inr (Or.inr (Or.inl (preconnected_subset_of_no_frontier hA
      (isPreconnected_univ.prod (convex_Ioi R).isPreconnected)
      (disjoint_left.mpr fun z hz hf => hz.2.not_ge (hFrontK hf).2.2)
      ⟨x,⟨mem_univ _,h₄⟩,hx⟩)))

end WP.V5.Stage1.CyclicMetric
