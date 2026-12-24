import Papers.WP.Proof.Geometry.ActualTruncatedBoundaryWord

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.RetainedSides
open WP.Topology.CyclicArcCircle

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
variable (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ)
variable (hf : OrbitSurface.area Γ univ ≠ ⊤)
variable (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
variable (hhigh : ∀ i : ActualIdealIndex Γ o F hD,
  actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) < actualHorocycleHeight (q i) δ)
variable (havoid : ∀ i : ActualIdealIndex Γ o F hD,
  Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
    (actualIdealForbidden Γ o F hD i))
variable (hdisj : Pairwise (fun i k : ActualIdealIndex Γ o F hD => Disjoint
  (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
  (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))

variable (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \ ⋃ i : ActualIdealIndex Γ o F hD,
  {z | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})

include hf hpole hhigh havoid hdisj in
/-- Meeting an ORIGINAL finite start forces the true retained arc parameter to zero. -/
theorem retainedArc_original_start_parameter (j : Fin (dirichletVertices Γ o F).card)
    (t : I) (he : klein (retainedSideArc Γ o F hD P q δ hq hδ hf j t) =
      orderedDirichletVertex Γ o F hD j) :
    t = 0 ∧ ‖orderedDirichletVertex Γ o F hD j‖ < 1 := by
  have hk : ‖orderedDirichletVertex Γ o F hD j‖ < 1 := he ▸ klein_norm_lt_one _
  refine ⟨?_, hk⟩
  apply injective_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj j
  apply klein_injective
  erw [retainedSideArc_zero, klein_retainedSideStartPoint]
  simpa only [retainedSideStart, dite_eq_right hk.ne] using he

include hf hpole hhigh havoid hdisj in
/-- The analogous statement at the original finish includes the closing side. -/
theorem retainedArc_original_finish_parameter (j : Fin (dirichletVertices Γ o F).card)
    (t : I) (he : klein (retainedSideArc Γ o F hD P q δ hq hδ hf j t) =
      orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)) :
    t = 1 ∧ ‖orderedDirichletVertex Γ o F hD
      (finRotate (dirichletVertices Γ o F).card j)‖ < 1 := by
  have hk : ‖orderedDirichletVertex Γ o F hD
      (finRotate (dirichletVertices Γ o F).card j)‖ < 1 := he ▸ klein_norm_lt_one _
  refine ⟨?_, hk⟩
  apply injective_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj j
  apply klein_injective
  erw [retainedSideArc_one, klein_retainedSideFinishPoint]
  simpa only [retainedSideFinish, dite_eq_right hk.ne] using he

include hf hpole hhigh havoid hdisj hcut in
/-- Exact fibers for two genuine retained geodesic arcs. -/
theorem actualBoundaryArc_side_side_fiber (i j : Fin (dirichletVertices Γ o F).card)
    (u v : I) (he : retainedSideArc Γ o F hD P q δ hq hδ hf i u =
      retainedSideArc Γ o F hD P q δ hq hδ hf j v) :
    CyclicFiber (actualBoundaryNext Γ o F hD) (.inl i, u) (.inl j, v) := by
  classical
  by_cases hij : i = j
  · subst j
    exact Or.inl (Prod.ext rfl
      (injective_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj i he))
  have hi : retainedSideArc Γ o F hD P q δ hq hδ hf i u ∈
      actualRetainedSide Γ o F hD δ i := by
    rw [← range_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut]
    exact ⟨u, rfl⟩
  have hj : retainedSideArc Γ o F hD P q δ hq hδ hf i u ∈
      actualRetainedSide Γ o F hD δ j := by
    rw [he, ← range_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut]
    exact ⟨v, rfl⟩
  have hI := distinct_cyclic_side_inter_endpoint Γ o F hD hf i j hij _ hi.1 hj.1
  have hJ := distinct_cyclic_side_inter_endpoint Γ o F hD hf j i (Ne.symm hij) _ hj.1 hi.1
  rcases hI with hI | hI <;> rcases hJ with hJ | hJ
  · exact (hij (orderedDirichletVertex_injective Γ o F hD (hI.symm.trans hJ))).elim
  · have hidx := orderedDirichletVertex_injective Γ o F hD (hI.symm.trans hJ)
    have hu := retainedArc_original_start_parameter Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj i u hI
    have hv := retainedArc_original_finish_parameter Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj j v (he ▸ hJ)
    refine Or.inr (Or.inr ⟨hu.1, hv.1, ?_⟩)
    simp only [actualBoundaryNext, refinedPermutation_inl, ← hidx, dite_eq_right hu.2.ne]
  · have hidx := orderedDirichletVertex_injective Γ o F hD (hI.symm.trans hJ)
    have hu := retainedArc_original_finish_parameter Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj i u hI
    have hv := retainedArc_original_start_parameter Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj j v (he ▸ hJ)
    refine Or.inr (Or.inl ⟨hu.1, hv.1, ?_⟩)
    simp only [actualBoundaryNext, refinedPermutation_inl, hidx, dite_eq_right hv.2.ne]
  · have hidx := orderedDirichletVertex_injective Γ o F hD (hI.symm.trans hJ)
    exact (hij ((finRotate (dirichletVertices Γ o F).card).injective hidx)).elim

include hf hpole hhigh havoid hdisj hcut in
/-- A retained side and a cut arc share only their genuine consecutive endpoints. -/
theorem actualBoundaryArc_side_horocycle_fiber (j : Fin (dirichletVertices Γ o F).card)
    (i : ActualIdealIndex Γ o F hD) (u v : I)
    (he : actualBoundaryArc Γ o F hD P q δ hq hδ hf (.inl j) u =
      actualBoundaryArc Γ o F hD P q δ hq hδ hf (.inr i) v) :
    CyclicFiber (actualBoundaryNext Γ o F hD) (.inl j, u) (.inr i, v) := by
  classical
  have hz : actualBoundaryArc Γ o F hD P q δ hq hδ hf (.inr i) v ∈
      actualRetainedSide Γ o F hD δ j := by
    rw [← he, actualBoundaryArc_side,
      ← range_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut]
    exact ⟨u, rfl⟩
  have hv := cut_arc_meets_retained_side_only_endpoints Γ o F hD P q δ hq hδ hf
    hpole hhigh i j v hz
  obtain ⟨_, _, hL, hR⟩ := actual_ideal_cut_endpoints Γ hf o F hD i (P i) (q i) δ
    (hq i) hδ (hpole i) (hhigh i) (havoid i)
  rcases hv with hv | hv
  · subst v
    have hidx : j = (finRotate (dirichletVertices Γ o F).card).symm i := by
      by_contra hn
      apply open_cyclic_side_avoids_other_side Γ o F hD hf
        ((finRotate (dirichletVertices Γ o F).card).symm i) j (Ne.symm hn) _ _ hz.1
      simpa only [Equiv.apply_symm_apply, actualBoundaryArc_horocycle,
        framedHorocycleArc_zero] using hR
    subst j
    have hu : u = 1 := by
      apply injective_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj
        ((finRotate (dirichletVertices Γ o F).card).symm i)
      erw [retainedSideArc_one, ideal_corner_previous_endpoint]
      exact he
    refine Or.inr (Or.inl ⟨hu, rfl, ?_⟩)
    simp only [actualBoundaryNext, refinedPermutation_inl, Equiv.apply_symm_apply,
      dite_eq_left i.property]
  · subst v
    have hidx : j = i.val := by
      by_contra hn
      apply open_cyclic_side_avoids_other_side Γ o F hD hf i j (Ne.symm hn) _ _ hz.1
      simpa only [actualBoundaryArc_horocycle, framedHorocycleArc_one] using hL
    subst j
    have hu : u = 0 := by
      apply injective_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj i
      erw [retainedSideArc_zero, ideal_corner_next_endpoint]
      exact he
    exact Or.inr (Or.inr ⟨hu, rfl, rfl⟩)

include hf hpole hhigh havoid hdisj hcut in
/-- All fibers of the ACTUAL piece map are proved, without an abstract Jordan input. -/
theorem actualBoundaryArc_fibers (a b : ActualBoundaryPiece Γ o F hD × I)
    (he : actualBoundaryArc Γ o F hD P q δ hq hδ hf a.1 a.2 =
      actualBoundaryArc Γ o F hD P q δ hq hδ hf b.1 b.2) :
    CyclicFiber (actualBoundaryNext Γ o F hD) a b := by
  rcases a with ⟨i, u⟩
  rcases b with ⟨j, v⟩
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      exact actualBoundaryArc_side_side_fiber Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut i j u v he
    | inr j =>
      exact actualBoundaryArc_side_horocycle_fiber Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut i j u v he
  | inr i =>
    cases j with
    | inl j =>
      exact CyclicFiber.symm _ (actualBoundaryArc_side_horocycle_fiber Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut j i v u he.symm)
    | inr j =>
      by_cases hij : i = j
      · subst j
        have huv : u = v := framedHorocycleArc_injective _ _ _ _ _
          (exists_ideal_corner_high_strip Γ hf o F hD i (P i) (hpole i)).1 he
        exact Or.inl (Prod.ext rfl huv)
      · exact (disjoint_left.mp
          (pairwise_disjoint_horocycle_cut_arcs Γ o F hD P q δ hq hδ hdisj hij)
          ⟨u, rfl⟩ ⟨v, he.symm⟩).elim

end WP.Geometry.HyperbolicDirichlet
