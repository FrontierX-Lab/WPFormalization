import Papers.WP.Proof.Geometry.ActualRetainedOpenCells
import Papers.WP.Proof.Geometry.ActualDirichletOpenCells

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.RetainedSides

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
variable (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ) (hf : OrbitSurface.area Γ univ ≠ ⊤)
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
variable (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
  ⋃ i : ActualIdealIndex Γ o F hD,
    {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})




/-- The same true r-to-l horocycle cut arc at an original ideal vertex. -/
def actualNativeCutArc (i : ActualIdealIndex Γ o F hD) : I → ℍ :=
  framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
    (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
    (idealCornerLeft Γ o F hD i (P i)) (idealCornerRight Γ o F hD i (P i))

def actualProjectedCutArc (i : ActualIdealIndex Γ o F hD) (t : I) : OrbitSurface Γ :=
  OrbitSurface.projection Γ (actualNativeCutArc Γ o F hD P q δ hq hδ i t)

theorem continuous_actualNativeCutArc (i : ActualIdealIndex Γ o F hD) :
    Continuous (actualNativeCutArc Γ o F hD P q δ hq hδ i) :=
  continuous_framedHorocycleArc _ _ _ _ _

theorem continuous_actualProjectedCutArc (i : ActualIdealIndex Γ o F hD) :
    Continuous (actualProjectedCutArc Γ o F hD P q δ hq hδ i) :=
  (OrbitSurface.continuous_projection Γ).comp (continuous_actualNativeCutArc _ _ _ _ _ _ _ _ _ _)

include hf hpole hhigh in
theorem actualNativeCutArc_mem_D (i : ActualIdealIndex Γ o F hD) (t : I) :
    actualNativeCutArc Γ o F hD P q δ hq hδ i t ∈ dirichletCell Γ o := by
  have hz : actualNativeCutArc Γ o F hD P q δ hq hδ i t ∈
      range (actualNativeCutArc Γ o F hD P q δ hq hδ i) := ⟨t, rfl⟩
  rw [actualNativeCutArc, actual_horocycle_cut_arc_range Γ hf o F hD i (P i) (hpole i)
    (actualHorocycleHeight (q i) δ) (actualHorocycleHeight_pos (q i) δ (hq i) hδ) (hhigh i)] at hz
  exact hz.1

include hf hpole hhigh hdisj hcut in
/-- Genuine horocycle arc points lie in the SAME actual depth-core lift. -/
theorem actualNativeCutArc_mem_L (i : ActualIdealIndex Γ o F hD) (t : I) :
    actualNativeCutArc Γ o F hD P q δ hq hδ i t ∈ actualTruncatedCell Γ o δ := by
  classical
  rw [hcut]
  refine ⟨actualNativeCutArc_mem_D Γ o F hD P q δ hq hδ hf hpole hhigh i t, ?_⟩
  simp only [mem_iUnion, mem_ofPred_eq, not_exists]
  intro k hk
  by_cases hki : k = i
  · subst k
    have him : ((P i)⁻¹ • actualNativeCutArc Γ o F hD P q δ hq hδ i t).im =
        actualHorocycleHeight (q i) δ := framedHorocycleArc_im _ _ _ _ _ t
    exact (not_lt_of_ge him.le hk)
  · have hi : klein (actualNativeCutArc Γ o F hD P q δ hq hδ i t) ∈
        actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ) :=
      framedHorocycleArc_klein_subset_cap _ _ _ _ _ ⟨_, ⟨t, rfl⟩, rfl⟩
    have hk' : klein (actualNativeCutArc Γ o F hD P q δ hq hδ i t) ∈
        actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ) :=
      subset_closure ⟨_, hk.le, rfl⟩
    exact disjoint_left.mp (hdisj hki) hk' hi

include hf hpole hhigh in
/-- Open horocycle parameters are in the original D interior, not the interior of Lδ. -/
theorem actualNativeCutArc_open_mem_interiorD (i : ActualIdealIndex Γ o F hD) (t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    actualNativeCutArc Γ o F hD P q δ hq hδ i t ∈ interior (dirichletCell Γ o) :=
  actual_horocycle_cut_arc_interior Γ hf o F hD i (P i) (hpole i)
    (actualHorocycleHeight (q i) δ) (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
    (hhigh i) t ht0 ht1

include hf hpole hhigh in
/-- The genuine original projection fiber is a singleton against ALL points of closed D. -/
theorem actualCutArc_open_projection_fiber (i : ActualIdealIndex Γ o F hD) (t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) (w : ℍ) (hw : w ∈ dirichletCell Γ o)
    (he : actualProjectedCutArc Γ o F hD P q δ hq hδ i t = OrbitSurface.projection Γ w) :
    actualNativeCutArc Γ o F hD P q δ hq hδ i t = w :=
  interior_dirichlet_projection_fiber Γ o _ w
    (actualNativeCutArc_open_mem_interiorD Γ o F hD P q δ hq hδ hf hpole hhigh i t ht0 ht1) hw he

include hf hpole hhigh hdisj in
/-- Distinct actual ideal indices stay distinct over open parameters, even at one cusp orbit. -/
theorem actualProjectedCutArc_fibers (i j : ActualIdealIndex Γ o F hD) (s t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (he : actualProjectedCutArc Γ o F hD P q δ hq hδ i s =
      actualProjectedCutArc Γ o F hD P q δ hq hδ j t) : i = j ∧ s = t := by
  have hphys := (actualCutArc_open_projection_fiber Γ o F hD P q δ hq hδ hf hpole hhigh
    j t ht0 ht1 _ (actualNativeCutArc_mem_D Γ o F hD P q δ hq hδ hf hpole hhigh i s) he.symm).symm
  have hij : i = j := by
    by_contra hn
    exact disjoint_left.mp (pairwise_disjoint_horocycle_cut_arcs Γ o F hD P q δ hq hδ hdisj hn)
      ⟨s, rfl⟩ ⟨t, hphys.symm⟩
  subst j
  exact ⟨rfl, framedHorocycleArc_injective _ _ _ _ _
    (exists_ideal_corner_high_strip Γ hf o F hD i (P i) (hpole i)).1 hphys⟩

include hf hpole hhigh in
/-- A genuine open cut arc cannot project to ANY original closed side point. -/
theorem actualProjectedCutArc_ne_originalSide (i : ActualIdealIndex Γ o F hD) (t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (j : Fin (dirichletVertices Γ o F).card) (w : ℍ)
    (hw : klein w ∈ actualCyclicEdge Γ o F hD j) :
    actualProjectedCutArc Γ o F hD P q δ hq hδ i t ≠ OrbitSurface.projection Γ w := by
  intro he
  have hphys := actualCutArc_open_projection_fiber Γ o F hD P q δ hq hδ hf hpole hhigh
    i t ht0 ht1 w (mem_dirichletCell_of_cyclicSide Γ hf o F hD j w hw) he
  have hwF : w ∈ frontier (dirichletCell Γ o) := by
    rw [frontier_dirichletCell_eq_cyclic_preimages Γ hf o F hD]
    exact mem_iUnion.mpr ⟨j, hw⟩
  have hwI : w ∈ interior (dirichletCell Γ o) := hphys ▸
    actualNativeCutArc_open_mem_interiorD Γ o F hD P q δ hq hδ hf hpole hhigh i t ht0 ht1
  exact (mem_frontier_iff_notMem_interior (mem_dirichletCell_of_cyclicSide Γ hf o F hD j w hw)).mp
    hwF hwI

include hf hpole hhigh havoid hdisj hcut in
theorem actualProjectedCutArc_open_avoids_zero (i : ActualIdealIndex Γ o F hD) (t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    actualProjectedCutArc Γ o F hD P q δ hq hδ i t ∉
      actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf := by
  intro hp
  obtain ⟨j, u, _, hu⟩ := projectedZero_represented_by_side_endpoints Γ o F hD P q δ hq hδ hf
    _ hp
  exact actualProjectedCutArc_ne_originalSide Γ o F hD P q δ hq hδ hf hpole hhigh i t ht0 ht1 j _
    (retainedArc_mem_actualSide Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut j u).1 hu.symm

include hf hpole hhigh havoid hdisj hcut in
/-- Even a closed selected retained parameter cannot project to an open cut parameter. -/
theorem actualProjectedRetainedCut_disjoint_open (c : actualUnorientedEdgeClasses Γ hf o F hD)
    (s t : I) (i : ActualIdealIndex Γ o F hD) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    actualProjectedRetainedArc Γ o F hD P q δ hq hδ hf c s ≠
      actualProjectedCutArc Γ o F hD P q δ hq hδ i t := by
  exact Ne.symm (actualProjectedCutArc_ne_originalSide Γ o F hD P q δ hq hδ hf hpole hhigh
    i t ht0 ht1 _ _ (retainedArc_mem_actualSide Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut _ s).1)

include hf hpole hhigh havoid hdisj hcut in
/-- A closed cut parameter cannot coincide in projection with any open retained parameter. -/
theorem actualProjectedCutRetained_disjoint_open (i : ActualIdealIndex Γ o F hD)
    (s t : I) (c : actualUnorientedEdgeClasses Γ hf o F hD)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    actualProjectedCutArc Γ o F hD P q δ hq hδ i s ≠
      actualProjectedRetainedArc Γ o F hD P q δ hq hδ hf c t := by
  classical
  by_cases hs0 : s = 0
  · subst s
    intro he
    have hz : actualProjectedRetainedArc Γ o F hD P q δ hq hδ hf c t ∈
        actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf := by
      rw [← he]
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(i, false), Finset.mem_univ _, ?_⟩
      exact congrArg (OrbitSurface.projection Γ)
        (ideal_corner_previous_endpoint Γ o F hD P q δ hq hδ hf i)
    exact retainedArc_open_avoids_zero Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut _ t ht0 ht1 hz
  by_cases hs1 : s = 1
  · subst s
    intro he
    have hz : actualProjectedRetainedArc Γ o F hD P q δ hq hδ hf c t ∈
        actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf := by
      rw [← he]
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(i, true), Finset.mem_univ _, ?_⟩
      exact congrArg (OrbitSurface.projection Γ)
        (ideal_corner_next_endpoint Γ o F hD P q δ hq hδ hf i)
    exact retainedArc_open_avoids_zero Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut _ t ht0 ht1 hz
  have h0 : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1
    (fun he => hs0 (Subtype.ext he.symm))
  have h1 : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2
    (fun he => hs1 (Subtype.ext he))
  exact Ne.symm (actualProjectedRetainedCut_disjoint_open Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut c t s i h0 h1)

/-- Actual horocycle endpoints attach to the SAME cut zero-skeleton; they may agree in quotient. -/
theorem actualProjectedCutArc_endpoints_mem_zero (i : ActualIdealIndex Γ o F hD) :
    actualProjectedCutArc Γ o F hD P q δ hq hδ i 0 ∈
      actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf ∧
    actualProjectedCutArc Γ o F hD P q δ hq hδ i 1 ∈
      actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf := by
  classical
  constructor
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(i, false), Finset.mem_univ _,
      congrArg (OrbitSurface.projection Γ)
        (ideal_corner_previous_endpoint Γ o F hD P q δ hq hδ hf i)⟩
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(i, true), Finset.mem_univ _,
      congrArg (OrbitSurface.projection Γ) (ideal_corner_next_endpoint Γ o F hD P q δ hq hδ hf i)⟩

include hf hpole hhigh havoid hdisj hcut in
/-- A one-arc ideal cycle is a genuine projected loop; only its open cell is injective. -/
theorem actualProjectedCutArc_loop_of_fixed_next (i : ActualIdealIndex Γ o F hD)
    (hi : actualIdealNext Γ o F hD hf i = i) :
    actualProjectedCutArc Γ o F hD P q δ hq hδ i 0 =
      actualProjectedCutArc Γ o F hD P q δ hq hδ i 1 := by
  have h := congrArg (OrbitSurface.projection Γ)
    (actual_left_cut_pairing Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut i)
  rw [OrbitSurface.projection_smul, hi] at h
  change OrbitSurface.projection Γ (actualNativeCutArc Γ o F hD P q δ hq hδ i 0) =
    OrbitSurface.projection Γ (actualNativeCutArc Γ o F hD P q δ hq hδ i 1)
  simp only [actualNativeCutArc]
  rw [← ideal_corner_previous_endpoint Γ o F hD P q δ hq hδ hf i,
    ← ideal_corner_next_endpoint Γ o F hD P q δ hq hδ hf i]
  exact h.symm

end WP.Geometry.HyperbolicDirichlet
