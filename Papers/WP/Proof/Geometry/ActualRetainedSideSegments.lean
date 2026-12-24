import Papers.WP.Proof.Geometry.ActualRetainedSideEndpoints

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.RetainedSides WP.Geometry.EuclideanConvexFan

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

include hf hpole in
/-- The removed tail at an original ideal START is exactly the strict initial scalar
interval on that actual original side. -/
theorem start_cap_iff_parameter_lt (j : Fin (dirichletVertices Γ o F).card)
    (hj : ‖orderedDirichletVertex Γ o F hD j‖ = 1) (s u : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu : u ∈ Icc 0 1)
    (hs : retainedSideStart Γ o F hD P q δ hq hδ j =
      AffineMap.lineMap (orderedDirichletVertex Γ o F hD j)
        (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)) s)
    (z : ℍ) (hz : klein z = AffineMap.lineMap (orderedDirichletVertex Γ o F hD j)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)) u) :
    actualHorocycleHeight (q ⟨j, hj⟩) δ < ((P ⟨j, hj⟩)⁻¹ • z).im ↔ u < s := by
  let a := orderedDirichletVertex Γ o F hD j
  let b := orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)
  let i : ActualIdealIndex Γ o F hD := ⟨j, hj⟩
  let c := framedHorocyclePoint (P i) (actualHorocycleHeight (q i) δ)
    (actualHorocycleHeight_pos (q i) δ (hq i) hδ) (idealCornerLeft Γ o F hD i (P i))
  have hc : klein c = AffineMap.lineMap a b s := by
    rw [← hs]
    simp only [retainedSideStart, dite_eq_left hj]
    rfl
  have hz' : klein z = AffineMap.lineMap a b u := hz
  have hline : orient (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
      (klein c) (klein z) = 0 := by
    rw [← hpole i]
    exact orient_zero_of_mem_same_segment a b (klein c) (klein z)
      (hc.symm ▸ lineMap_mem_segment ℝ _ _ ⟨hs0, hs1⟩) (hz'.symm ▸ lineMap_mem_segment ℝ _ _ hu)
  have hcY : ((P i)⁻¹ • c).im = actualHorocycleHeight (q i) δ := by
    simp only [c, framedHorocyclePoint_im]
  rw [framed_strict_tail_iff (P i) (actualHorocycleHeight (q i) δ) c z hcY hline,
    ← hpole i, hz', hc]
  have hab : a ≠ b := orderedDirichletVertex_adjacent_ne Γ hf o F hD j
  have htail : AffineMap.lineMap a b u ∈ segment ℝ (AffineMap.lineMap a b s) a ↔
      0 ≤ u ∧ u ≤ s := by
    rw [segment_symm]
    simpa only [AffineMap.lineMap_apply_zero] using
      lineMap_mem_subsegment_iff a b hab 0 s u hs0
  rw [htail]
  constructor
  · rintro ⟨⟨_, hus⟩, hne⟩
    apply hus.lt_of_ne
    intro he
    exact hne (congrArg (AffineMap.lineMap a b) he)
  · intro hus
    exact ⟨⟨hu.1, hus.le⟩, fun he => hus.ne ((AffineMap.lineMap_injective ℝ hab) he)⟩

include hf hpole in
/-- The removed tail at an original ideal FINISH is exactly the strict final scalar
interval, on the same original side and with the original closing permutation. -/
theorem finish_cap_iff_parameter_gt (j : Fin (dirichletVertices Γ o F).card)
    (hk : ‖orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)‖ = 1)
    (t u : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : u ∈ Icc 0 1)
    (ht : retainedSideFinish Γ o F hD P q δ hq hδ j =
      AffineMap.lineMap (orderedDirichletVertex Γ o F hD j)
        (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)) t)
    (z : ℍ) (hz : klein z = AffineMap.lineMap (orderedDirichletVertex Γ o F hD j)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)) u) :
    let i : ActualIdealIndex Γ o F hD := ⟨finRotate (dirichletVertices Γ o F).card j, hk⟩
    actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im ↔ t < u := by
  dsimp only
  let a := orderedDirichletVertex Γ o F hD j
  let b := orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)
  let i : ActualIdealIndex Γ o F hD := ⟨finRotate (dirichletVertices Γ o F).card j, hk⟩
  let c := framedHorocyclePoint (P i) (actualHorocycleHeight (q i) δ)
    (actualHorocycleHeight_pos (q i) δ (hq i) hδ) (idealCornerRight Γ o F hD i (P i))
  have hc : klein c = AffineMap.lineMap a b t := by
    rw [← ht]
    simp only [retainedSideFinish, dite_eq_left hk]
    rfl
  have hz' : klein z = AffineMap.lineMap a b u := hz
  have hline : orient (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
      (klein c) (klein z) = 0 := by
    rw [← hpole i]
    exact orient_zero_of_mem_same_segment b a (klein c) (klein z)
      (by rw [segment_symm, hc]; exact lineMap_mem_segment ℝ _ _ ⟨ht0, ht1⟩)
      (by rw [segment_symm, hz']; exact lineMap_mem_segment ℝ _ _ hu)
  have hcY : ((P i)⁻¹ • c).im = actualHorocycleHeight (q i) δ := by
    simp only [c, framedHorocyclePoint_im]
  rw [framed_strict_tail_iff (P i) (actualHorocycleHeight (q i) δ) c z hcY hline,
    ← hpole i, hz', hc]
  have hab : a ≠ b := orderedDirichletVertex_adjacent_ne Γ hf o F hD j
  have htail : AffineMap.lineMap a b u ∈ segment ℝ (AffineMap.lineMap a b t) b ↔
      t ≤ u ∧ u ≤ 1 := by
    simpa only [AffineMap.lineMap_apply_one] using lineMap_mem_subsegment_iff a b hab t 1 u ht1
  rw [htail]
  constructor
  · rintro ⟨⟨htu, _⟩, hne⟩
    apply htu.lt_of_ne
    intro he
    exact hne (congrArg (AffineMap.lineMap a b) he.symm)
  · intro htu
    exact ⟨⟨htu.le, hu.2⟩, fun he => htu.ne' ((AffineMap.lineMap_injective ℝ hab) he)⟩

include havoid in
/-- A nonincident original side meets no removed cap at all. -/
theorem no_cap_on_nonincident_side (i : ActualIdealIndex Γ o F hD)
    (j : Fin (dirichletVertices Γ o F).card) (hj : j ≠ i.val)
    (hk : finRotate (dirichletVertices Γ o F).card j ≠ i.val)
    (z : ℍ) (hz : klein z ∈ actualCyclicEdge Γ o F hD j) :
    ¬ actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im := by
  intro hh
  have hcap : klein z ∈ actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ) :=
    subset_closure ⟨z, hh.le, rfl⟩
  exact disjoint_left.mp (havoid i) hcap (Or.inr (mem_iUnion.mpr ⟨⟨j, hj, hk⟩, hz⟩))

include hf hpole hhigh havoid hdisj in
/-- The image of each ACTUAL retained side is precisely the single ordered nondegenerate
closed segment between its actual finite cut/original endpoints. -/
theorem klein_actualRetainedSide_eq_segment
    (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
      ⋃ i : ActualIdealIndex Γ o F hD,
        {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})
    (j : Fin (dirichletVertices Γ o F).card) :
    klein '' actualRetainedSide Γ o F hD δ j =
      segment ℝ (retainedSideStart Γ o F hD P q δ hq hδ j)
        (retainedSideFinish Γ o F hD P q δ hq hδ j) := by
  classical
  let a := orderedDirichletVertex Γ o F hD j
  let b := orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)
  have hab : a ≠ b := orderedDirichletVertex_adjacent_ne Γ hf o F hD j
  obtain ⟨s, t, hs0, hst, ht1, hs, ht⟩ :=
    retainedSideEndpoints_ordered Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj j
  have hAB : segment ℝ (retainedSideStart Γ o F hD P q δ hq hδ j)
      (retainedSideFinish Γ o F hD P q δ hq hδ j) =
        AffineMap.lineMap a b '' Icc s t := by
    rw [hs, ht, ← image_segment ℝ (AffineMap.lineMap a b) s t, segment_eq_Icc hst.le]
  ext w
  rw [hAB]
  constructor
  · rintro ⟨z, ⟨hzE, hzS⟩, rfl⟩
    change klein z ∈ segment ℝ a b at hzE
    rw [segment_eq_image_lineMap] at hzE
    obtain ⟨u, hu, he⟩ := hzE
    have hz : klein z = AffineMap.lineMap a b u := he.symm
    rw [hcut] at hzS
    refine ⟨u, ⟨?_, ?_⟩, he⟩
    · by_cases hj : ‖orderedDirichletVertex Γ o F hD j‖ = 1
      · apply le_of_not_gt
        intro huS
        exact hzS.2 (mem_iUnion.mpr ⟨⟨j, hj⟩,
          (start_cap_iff_parameter_lt Γ o F hD P q δ hq hδ hf hpole
            j hj s u hs0 (hst.le.trans ht1) hu hs z hz).mpr huS⟩)
      · have hsEq : s = 0 := (AffineMap.lineMap_injective ℝ hab) (by
          simpa only [retainedSideStart, dite_eq_right hj, AffineMap.lineMap_apply_zero]
            using hs.symm)
        simpa only [hsEq] using hu.1
    · by_cases hk :
        ‖orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)‖ = 1
      · apply le_of_not_gt
        intro huT
        exact hzS.2 (mem_iUnion.mpr ⟨⟨finRotate (dirichletVertices Γ o F).card j, hk⟩,
          (finish_cap_iff_parameter_gt Γ o F hD P q δ hq hδ hf hpole
            j hk t u (hs0.trans hst.le) ht1 hu ht z hz).mpr huT⟩)
      · have htEq : t = 1 := (AffineMap.lineMap_injective ℝ hab) (by
          simpa only [retainedSideFinish, dite_eq_right hk, AffineMap.lineMap_apply_one]
            using ht.symm)
        simpa only [htEq] using hu.2
  · rintro ⟨u, hu, rfl⟩
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans hu.1, hu.2.trans ht1⟩
    have hnA := (retainedSideEndpoints_norm_lt_one Γ o F hD P q δ hq hδ hf j).1
    have hnB := (retainedSideEndpoints_norm_lt_one Γ o F hD P q δ hq hδ hf j).2
    have hn : AffineMap.lineMap a b u ∈ ball (0 : ℂ) 1 := by
      have hm : AffineMap.lineMap a b u ∈ segment ℝ
          (retainedSideStart Γ o F hD P q δ hq hδ j)
          (retainedSideFinish Γ o F hD P q δ hq hδ j) := by
        rw [hAB]; exact ⟨u, hu, rfl⟩
      exact (convex_ball (0 : ℂ) 1).segment_subset (by simpa using hnA) (by simpa using hnB) hm
    let z := kleinHomeomorph.symm ⟨AffineMap.lineMap a b u, hn⟩
    have hz : klein z = AffineMap.lineMap a b u :=
      congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
    have hzE : klein z ∈ actualCyclicEdge Γ o F hD j := by
      rw [hz]; exact lineMap_mem_segment ℝ _ _ hu01
    have hzP : klein z ∈ fullKleinPolyhedron Γ o F :=
      (isClosed_fullKleinPolyhedron Γ o F).frontier_subset
        (cyclic_neighbour_chord_subset_frontier Γ hf o F hD j hzE)
    have hzD : z ∈ dirichletCell Γ o := by
      rw [hD]
      exact fun β hβ => (dist_le_iff_klein_halfplane o (β • o) z).mpr (hzP β hβ)
    refine ⟨z, ⟨hzE, ?_⟩, hz⟩
    rw [hcut]
    refine ⟨hzD, fun hh => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hh
    by_cases hji : j = i.val
    · have hj : ‖orderedDirichletVertex Γ o F hD j‖ = 1 := hji.symm ▸ i.property
      have hiEq : (⟨j, hj⟩ : ActualIdealIndex Γ o F hD) = i := Subtype.ext hji
      have hb := (start_cap_iff_parameter_lt Γ o F hD P q δ hq hδ hf hpole
        j hj s u hs0 (hst.le.trans ht1) hu01 hs z hz).mp (hiEq.symm ▸ hi)
      exact (not_lt_of_ge hu.1) hb
    · by_cases hki : finRotate (dirichletVertices Γ o F).card j = i.val
      · have hk :
            ‖orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)‖ = 1 :=
          hki.symm ▸ i.property
        have hiEq :
            (⟨finRotate (dirichletVertices Γ o F).card j, hk⟩ : ActualIdealIndex Γ o F hD) = i :=
          Subtype.ext hki
        have hb := (finish_cap_iff_parameter_gt Γ o F hD P q δ hq hδ hf hpole
          j hk t u (hs0.trans hst.le) ht1 hu01 ht z hz).mp (hiEq.symm ▸ hi)
        exact (not_lt_of_ge hu.2) hb
      · exact no_cap_on_nonincident_side Γ o F hD P q δ havoid i j hji hki z hzE hi

include hf in
/-- The true finite original point at the retained start, via the actual Klein inverse. -/
def retainedSideStartPoint (j : Fin (dirichletVertices Γ o F).card) : ℍ :=
  kleinHomeomorph.symm ⟨retainedSideStart Γ o F hD P q δ hq hδ j,
    by simpa using (retainedSideEndpoints_norm_lt_one Γ o F hD P q δ hq hδ hf j).1⟩

include hf in
/-- The true finite original point at the retained finish. -/
def retainedSideFinishPoint (j : Fin (dirichletVertices Γ o F).card) : ℍ :=
  kleinHomeomorph.symm ⟨retainedSideFinish Γ o F hD P q δ hq hδ j,
    by simpa using (retainedSideEndpoints_norm_lt_one Γ o F hD P q δ hq hδ hf j).2⟩

@[simp] theorem klein_retainedSideStartPoint (j : Fin (dirichletVertices Γ o F).card) :
    klein (retainedSideStartPoint Γ o F hD P q δ hq hδ hf j) =
      retainedSideStart Γ o F hD P q δ hq hδ j :=
  congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)

@[simp] theorem klein_retainedSideFinishPoint (j : Fin (dirichletVertices Γ o F).card) :
    klein (retainedSideFinishPoint Γ o F hD P q δ hq hδ hf j) =
      retainedSideFinish Γ o F hD P q δ hq hδ j :=
  congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)

include hf in
/-- The ACTUAL inverse-Klein geodesic arc, not a Euclidean line in Poincare coordinates. -/
def retainedSideArc (j : Fin (dirichletVertices Γ o F).card) : Icc (0 : ℝ) 1 → ℍ :=
  fun t => kleinSegment (retainedSideStartPoint Γ o F hD P q δ hq hδ hf j)
    (retainedSideFinishPoint Γ o F hD P q δ hq hδ hf j) t

@[simp] theorem klein_retainedSideArc (j : Fin (dirichletVertices Γ o F).card)
    (t : Icc (0 : ℝ) 1) : klein (retainedSideArc Γ o F hD P q δ hq hδ hf j t) =
      AffineMap.lineMap (retainedSideStart Γ o F hD P q δ hq hδ j)
        (retainedSideFinish Γ o F hD P q δ hq hδ j) (t : ℝ) := by
  simp only [retainedSideArc, klein_kleinSegment, klein_retainedSideStartPoint,
    klein_retainedSideFinishPoint, AffineMap.lineMap_apply_module]

theorem retainedSideArc_zero (j : Fin (dirichletVertices Γ o F).card) :
    retainedSideArc Γ o F hD P q δ hq hδ hf j ⟨0, by norm_num⟩ =
      retainedSideStartPoint Γ o F hD P q δ hq hδ hf j := kleinSegment_zero _ _

theorem retainedSideArc_one (j : Fin (dirichletVertices Γ o F).card) :
    retainedSideArc Γ o F hD P q δ hq hδ hf j ⟨1, by norm_num⟩ =
      retainedSideFinishPoint Γ o F hD P q δ hq hδ hf j := kleinSegment_one _ _

theorem continuous_retainedSideArc (j : Fin (dirichletVertices Γ o F).card) :
    Continuous (retainedSideArc Γ o F hD P q δ hq hδ hf j) :=
  (continuous_kleinSegment _).comp (continuous_const.prodMk continuous_id)

include hf hpole hhigh havoid hdisj in
/-- The actual retained endpoints are proved distinct, for every original side. -/
theorem retainedSideEndpoints_ne (j : Fin (dirichletVertices Γ o F).card) :
    retainedSideStart Γ o F hD P q δ hq hδ j ≠ retainedSideFinish Γ o F hD P q δ hq hδ j := by
  obtain ⟨s, t, _, hst, _, hs, ht⟩ :=
    retainedSideEndpoints_ordered Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj j
  intro he
  have hne := orderedDirichletVertex_adjacent_ne Γ hf o F hD j
  exact hst.ne ((AffineMap.lineMap_injective ℝ hne) (hs.symm.trans (he.trans ht)))

include hf hpole hhigh havoid hdisj in
theorem injective_retainedSideArc (j : Fin (dirichletVertices Γ o F).card) :
    Function.Injective (retainedSideArc Γ o F hD P q δ hq hδ hf j) := by
  intro s t he
  apply Subtype.ext
  apply AffineMap.lineMap_injective ℝ
    (retainedSideEndpoints_ne Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj j)
  simpa only [klein_retainedSideArc] using congrArg klein he

include hf hpole hhigh havoid hdisj in
/-- Exact range of the actual continuous injective arc is the SAME actual retained side. -/
theorem range_retainedSideArc
    (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
      ⋃ i : ActualIdealIndex Γ o F hD,
        {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})
    (j : Fin (dirichletVertices Γ o F).card) :
    range (retainedSideArc Γ o F hD P q δ hq hδ hf j) = actualRetainedSide Γ o F hD δ j := by
  have hm := klein_actualRetainedSide_eq_segment Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut j
  have he (z : ℍ) : klein z ∈ segment ℝ (retainedSideStart Γ o F hD P q δ hq hδ j)
      (retainedSideFinish Γ o F hD P q δ hq hδ j) ↔ z ∈ actualRetainedSide Γ o F hD δ j := by
    rw [← hm]
    constructor
    · rintro ⟨w, hw, hwz⟩
      exact klein_injective hwz ▸ hw
    · exact fun hz => ⟨z, hz, rfl⟩
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    apply (he _).mp
    rw [klein_retainedSideArc]
    exact lineMap_mem_segment ℝ _ _ t.property
  · intro hz
    have hk := (he z).mpr hz
    rw [segment_eq_image_lineMap] at hk
    obtain ⟨t, ht, htz⟩ := hk
    refine ⟨⟨t, ht⟩, klein_injective ?_⟩
    rw [klein_retainedSideArc]
    exact htz

/-- The entire actual arc lies on a genuine isometric real line for the ORIGINAL
Poincare metric. Its affine Klein parameter is not asserted unit speed. -/
theorem retainedSideArc_isometric_line (j : Fin (dirichletVertices Γ o F).card) :
    ∃ f : ℝ → ℍ, Isometry f ∧ ∀ t, retainedSideArc Γ o F hD P q δ hq hδ hf j t ∈ range f := by
  obtain ⟨f, hF, _, _, hpath⟩ := kleinSegment_isometric_line
    (retainedSideStartPoint Γ o F hD P q δ hq hδ hf j)
    (retainedSideFinishPoint Γ o F hD P q δ hq hδ hf j)
  exact ⟨f, hF, hpath⟩

end WP.Geometry.HyperbolicDirichlet
