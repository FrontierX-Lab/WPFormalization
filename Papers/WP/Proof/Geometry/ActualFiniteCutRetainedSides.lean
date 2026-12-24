import Papers.WP.Proof.Geometry.MixedRetainedSideEndpoints

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.FiniteHalfspaces WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicCusps WP.Geometry.RetainedSides WP.Geometry.EuclideanConvexFan

variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (c : ℂ) (hc : c ∈ interior (affineRegion f))
variable (P : MixedIdealIndex f c hc → SL(2, ℝ)) (q : MixedIdealIndex f c hc → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ)
variable (hcompact : IsCompact (affineRegion f))
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
variable (hpole : ∀ i : MixedIdealIndex f c hc, orderedAffineVertex f c hc i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
variable (hstrip : ∀ i : MixedIdealIndex f c hc, ∀ x : ℍ,
  actualHorocycleHeight (q i) δ ≤ ((P i)⁻¹ • x).im →
    (klein x ∈ affineRegion f ↔ mixedIdealLeft f c hc i (P i) ≤ ((P i)⁻¹ • x).re ∧
      ((P i)⁻¹ • x).re ≤ mixedIdealRight f c hc i (P i)))
variable (havoid : ∀ i : MixedIdealIndex f c hc,
  Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
    (mixedIdealForbidden f c hc i))
variable (hdisj : Pairwise (fun i k : MixedIdealIndex f c hc => Disjoint
  (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
  (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))

/-- The restriction of an actual given region to the original genuine cyclic side. -/
def mixedRetainedSide (A : Set ℍ) (j : Fin (affineVertices f).card) : Set ℍ :=
  {x : ℍ | klein x ∈ segment ℝ (orderedAffineVertex f c hc j)
    (orderedAffineVertex f c hc (finRotate (affineVertices f).card j))} ∩ A

include hcompact hpole in
/-- The removed tail at an original ideal START is exactly the strict initial scalar
interval on that actual original side. -/
theorem mixed_start_cap_iff_parameter_lt (j : Fin (affineVertices f).card)
    (hj : ‖orderedAffineVertex f c hc j‖ = 1) (s u : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu : u ∈ Icc 0 1)
    (hs : mixedRetainedSideStart f c hc P q δ hq hδ j =
      AffineMap.lineMap (orderedAffineVertex f c hc j)
        (orderedAffineVertex f c hc (finRotate (affineVertices f).card j)) s)
    (z : ℍ) (hz : klein z = AffineMap.lineMap (orderedAffineVertex f c hc j)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card j)) u) :
    actualHorocycleHeight (q ⟨j, hj⟩) δ < ((P ⟨j, hj⟩)⁻¹ • z).im ↔ u < s := by
  let a := orderedAffineVertex f c hc j
  let b := orderedAffineVertex f c hc (finRotate (affineVertices f).card j)
  let i : MixedIdealIndex f c hc := ⟨j, hj⟩
  let cutA := framedHorocyclePoint (P i) (actualHorocycleHeight (q i) δ)
    (actualHorocycleHeight_pos (q i) δ (hq i) hδ) (mixedIdealLeft f c hc i (P i))
  have hcoord : klein cutA = AffineMap.lineMap a b s := by
    rw [← hs]
    simp only [mixedRetainedSideStart, dite_eq_left hj]
    rfl
  have hz' : klein z = AffineMap.lineMap a b u := hz
  have hline : orient (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
      (klein cutA) (klein z) = 0 := by
    rw [← hpole i]
    exact orient_zero_of_mem_same_segment a b (klein cutA) (klein z)
      (hcoord.symm ▸ lineMap_mem_segment ℝ _ _ ⟨hs0, hs1⟩) (hz'.symm ▸ lineMap_mem_segment ℝ _ _ hu)
  have hcY : ((P i)⁻¹ • cutA).im = actualHorocycleHeight (q i) δ := by
    simp only [cutA, framedHorocyclePoint_im]
  rw [framed_strict_tail_iff (P i) (actualHorocycleHeight (q i) δ) cutA z hcY hline,
    ← hpole i, hz', hcoord]
  have hab : a ≠ b := orderedAffineVertex_adjacent_ne f hcompact c hc j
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

include hcompact hpole in
/-- The removed tail at an original ideal FINISH is exactly the strict final scalar
interval, on the same original side and with the original closing permutation. -/
theorem mixed_finish_cap_iff_parameter_gt (j : Fin (affineVertices f).card)
    (hk : ‖orderedAffineVertex f c hc (finRotate (affineVertices f).card j)‖ = 1)
    (t u : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : u ∈ Icc 0 1)
    (ht : mixedRetainedSideFinish f c hc P q δ hq hδ j =
      AffineMap.lineMap (orderedAffineVertex f c hc j)
        (orderedAffineVertex f c hc (finRotate (affineVertices f).card j)) t)
    (z : ℍ) (hz : klein z = AffineMap.lineMap (orderedAffineVertex f c hc j)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card j)) u) :
    let i : MixedIdealIndex f c hc := ⟨finRotate (affineVertices f).card j, hk⟩
    actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im ↔ t < u := by
  dsimp only
  let a := orderedAffineVertex f c hc j
  let b := orderedAffineVertex f c hc (finRotate (affineVertices f).card j)
  let i : MixedIdealIndex f c hc := ⟨finRotate (affineVertices f).card j, hk⟩
  let cutA := framedHorocyclePoint (P i) (actualHorocycleHeight (q i) δ)
    (actualHorocycleHeight_pos (q i) δ (hq i) hδ) (mixedIdealRight f c hc i (P i))
  have hcoord : klein cutA = AffineMap.lineMap a b t := by
    rw [← ht]
    simp only [mixedRetainedSideFinish, dite_eq_left hk]
    rfl
  have hz' : klein z = AffineMap.lineMap a b u := hz
  have hline : orient (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
      (klein cutA) (klein z) = 0 := by
    rw [← hpole i]
    exact orient_zero_of_mem_same_segment b a (klein cutA) (klein z)
      (by rw [segment_symm, hcoord]; exact lineMap_mem_segment ℝ _ _ ⟨ht0, ht1⟩)
      (by rw [segment_symm, hz']; exact lineMap_mem_segment ℝ _ _ hu)
  have hcY : ((P i)⁻¹ • cutA).im = actualHorocycleHeight (q i) δ := by
    simp only [cutA, framedHorocyclePoint_im]
  rw [framed_strict_tail_iff (P i) (actualHorocycleHeight (q i) δ) cutA z hcY hline,
    ← hpole i, hz', hcoord]
  have hab : a ≠ b := orderedAffineVertex_adjacent_ne f hcompact c hc j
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
theorem mixed_no_cap_on_nonincident_side (i : MixedIdealIndex f c hc)
    (j : Fin (affineVertices f).card) (hj : j ≠ i.val)
    (hk : finRotate (affineVertices f).card j ≠ i.val)
    (z : ℍ) (hz : klein z ∈ segment ℝ (orderedAffineVertex f c hc j)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card j))) :
    ¬ actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im := by
  intro hh
  have hcap : klein z ∈ actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ) :=
    subset_closure ⟨z, hh.le, rfl⟩
  exact disjoint_left.mp (havoid i) hcap (Or.inr (mem_iUnion.mpr ⟨⟨j, hj, hk⟩, hz⟩))

include hcompact hsub hpole hstrip havoid hdisj in
/-- The image of each ACTUAL retained side is precisely the single ordered nondegenerate
closed segment between its actual finite cut/original endpoints. -/
theorem klein_mixedRetainedSide_eq_segment
    (A : Set ℍ) (hcut : A = {x : ℍ | klein x ∈ affineRegion f} \
      ⋃ i : MixedIdealIndex f c hc,
        {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})
    (j : Fin (affineVertices f).card) :
    klein '' mixedRetainedSide f c hc A j =
      segment ℝ (mixedRetainedSideStart f c hc P q δ hq hδ j)
        (mixedRetainedSideFinish f c hc P q δ hq hδ j) := by
  classical
  let a := orderedAffineVertex f c hc j
  let b := orderedAffineVertex f c hc (finRotate (affineVertices f).card j)
  have hab : a ≠ b := orderedAffineVertex_adjacent_ne f hcompact c hc j
  obtain ⟨s, t, hs0, hst, ht1, hs, ht⟩ :=
    mixedRetainedSideEndpoints_ordered f c hc P q δ hq hδ hcompact hsub hpole hstrip havoid hdisj j
  have hAB : segment ℝ (mixedRetainedSideStart f c hc P q δ hq hδ j)
      (mixedRetainedSideFinish f c hc P q δ hq hδ j) =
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
    · by_cases hj : ‖orderedAffineVertex f c hc j‖ = 1
      · apply le_of_not_gt
        intro huS
        exact hzS.2 (mem_iUnion.mpr ⟨⟨j, hj⟩,
          (mixed_start_cap_iff_parameter_lt f c hc P q δ hq hδ hcompact hpole
            j hj s u hs0 (hst.le.trans ht1) hu hs z hz).mpr huS⟩)
      · have hsEq : s = 0 := (AffineMap.lineMap_injective ℝ hab) (by
          simpa only [mixedRetainedSideStart, dite_eq_right hj, AffineMap.lineMap_apply_zero]
            using hs.symm)
        simpa only [hsEq] using hu.1
    · by_cases hk :
        ‖orderedAffineVertex f c hc (finRotate (affineVertices f).card j)‖ = 1
      · apply le_of_not_gt
        intro huT
        exact hzS.2 (mem_iUnion.mpr ⟨⟨finRotate (affineVertices f).card j, hk⟩,
          (mixed_finish_cap_iff_parameter_gt f c hc P q δ hq hδ hcompact hpole
            j hk t u (hs0.trans hst.le) ht1 hu ht z hz).mpr huT⟩)
      · have htEq : t = 1 := (AffineMap.lineMap_injective ℝ hab) (by
          simpa only [mixedRetainedSideFinish, dite_eq_right hk, AffineMap.lineMap_apply_one]
            using ht.symm)
        simpa only [htEq] using hu.2
  · rintro ⟨u, hu, rfl⟩
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans hu.1, hu.2.trans ht1⟩
    have hnA := (mixedRetainedSideEndpoints_norm_lt_one f c hc P q δ hq hδ hsub j).1
    have hnB := (mixedRetainedSideEndpoints_norm_lt_one f c hc P q δ hq hδ hsub j).2
    have hn : AffineMap.lineMap a b u ∈ ball (0 : ℂ) 1 := by
      have hm : AffineMap.lineMap a b u ∈ segment ℝ
          (mixedRetainedSideStart f c hc P q δ hq hδ j)
          (mixedRetainedSideFinish f c hc P q δ hq hδ j) := by
        rw [hAB]; exact ⟨u, hu, rfl⟩
      exact (convex_ball (0 : ℂ) 1).segment_subset (by simpa using hnA) (by simpa using hnB) hm
    let z := kleinHomeomorph.symm ⟨AffineMap.lineMap a b u, hn⟩
    have hz : klein z = AffineMap.lineMap a b u :=
      congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
    have hzE : klein z ∈ segment ℝ (orderedAffineVertex f c hc j)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card j)) := by
      rw [hz]; exact lineMap_mem_segment ℝ _ _ hu01
    have hzD : klein z ∈ affineRegion f :=
      (convex_affineRegion f).segment_subset (orderedAffineVertex_extreme f c hc j).1
        (orderedAffineVertex_extreme f c hc (finRotate (affineVertices f).card j)).1 hzE
    refine ⟨z, ⟨hzE, ?_⟩, hz⟩
    rw [hcut]
    refine ⟨hzD, fun hh => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hh
    by_cases hji : j = i.val
    · have hj : ‖orderedAffineVertex f c hc j‖ = 1 := hji.symm ▸ i.property
      have hiEq : (⟨j, hj⟩ : MixedIdealIndex f c hc) = i := Subtype.ext hji
      have hb := (mixed_start_cap_iff_parameter_lt f c hc P q δ hq hδ hcompact hpole
        j hj s u hs0 (hst.le.trans ht1) hu01 hs z hz).mp (hiEq.symm ▸ hi)
      exact (not_lt_of_ge hu.1) hb
    · by_cases hki : finRotate (affineVertices f).card j = i.val
      · have hk :
            ‖orderedAffineVertex f c hc (finRotate (affineVertices f).card j)‖ = 1 :=
          hki.symm ▸ i.property
        have hiEq :
            (⟨finRotate (affineVertices f).card j, hk⟩ : MixedIdealIndex f c hc) = i :=
          Subtype.ext hki
        have hb := (mixed_finish_cap_iff_parameter_gt f c hc P q δ hq hδ hcompact hpole
          j hk t u (hs0.trans hst.le) ht1 hu01 ht z hz).mp (hiEq.symm ▸ hi)
        exact (not_lt_of_ge hu.2) hb
      · exact mixed_no_cap_on_nonincident_side f c hc P q δ havoid i j hji hki z hzE hi

include hsub in
/-- The true finite original point at the retained start, via the actual Klein inverse. -/
def mixedRetainedSideStartPoint (j : Fin (affineVertices f).card) : ℍ :=
  kleinHomeomorph.symm ⟨mixedRetainedSideStart f c hc P q δ hq hδ j,
    by simpa using (mixedRetainedSideEndpoints_norm_lt_one f c hc P q δ hq hδ hsub j).1⟩

include hsub in
/-- The true finite original point at the retained finish. -/
def mixedRetainedSideFinishPoint (j : Fin (affineVertices f).card) : ℍ :=
  kleinHomeomorph.symm ⟨mixedRetainedSideFinish f c hc P q δ hq hδ j,
    by simpa using (mixedRetainedSideEndpoints_norm_lt_one f c hc P q δ hq hδ hsub j).2⟩

@[simp] theorem klein_mixedRetainedSideStartPoint (j : Fin (affineVertices f).card) :
    klein (mixedRetainedSideStartPoint f c hc P q δ hq hδ hsub j) =
      mixedRetainedSideStart f c hc P q δ hq hδ j :=
  congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)

@[simp] theorem klein_mixedRetainedSideFinishPoint (j : Fin (affineVertices f).card) :
    klein (mixedRetainedSideFinishPoint f c hc P q δ hq hδ hsub j) =
      mixedRetainedSideFinish f c hc P q δ hq hδ j :=
  congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)

include hsub in
/-- The ACTUAL inverse-Klein geodesic arc, not a Euclidean line in Poincare coordinates. -/
def mixedRetainedSideArc (j : Fin (affineVertices f).card) : Icc (0 : ℝ) 1 → ℍ :=
  fun t => kleinSegment (mixedRetainedSideStartPoint f c hc P q δ hq hδ hsub j)
    (mixedRetainedSideFinishPoint f c hc P q δ hq hδ hsub j) t

@[simp] theorem klein_mixedRetainedSideArc (j : Fin (affineVertices f).card)
    (t : Icc (0 : ℝ) 1) : klein (mixedRetainedSideArc f c hc P q δ hq hδ hsub j t) =
      AffineMap.lineMap (mixedRetainedSideStart f c hc P q δ hq hδ j)
        (mixedRetainedSideFinish f c hc P q δ hq hδ j) (t : ℝ) := by
  simp only [mixedRetainedSideArc, klein_kleinSegment, klein_mixedRetainedSideStartPoint,
    klein_mixedRetainedSideFinishPoint, AffineMap.lineMap_apply_module]

theorem mixedRetainedSideArc_zero (j : Fin (affineVertices f).card) :
    mixedRetainedSideArc f c hc P q δ hq hδ hsub j ⟨0, by norm_num⟩ =
      mixedRetainedSideStartPoint f c hc P q δ hq hδ hsub j := kleinSegment_zero _ _

theorem mixedRetainedSideArc_one (j : Fin (affineVertices f).card) :
    mixedRetainedSideArc f c hc P q δ hq hδ hsub j ⟨1, by norm_num⟩ =
      mixedRetainedSideFinishPoint f c hc P q δ hq hδ hsub j := kleinSegment_one _ _

theorem continuous_mixedRetainedSideArc (j : Fin (affineVertices f).card) :
    Continuous (mixedRetainedSideArc f c hc P q δ hq hδ hsub j) :=
  (continuous_kleinSegment _).comp (continuous_const.prodMk continuous_id)

include hcompact hsub hpole hstrip havoid hdisj in
/-- The actual retained endpoints are proved distinct, for every original side. -/
theorem mixedRetainedSideEndpoints_ne (j : Fin (affineVertices f).card) :
    mixedRetainedSideStart f c hc P q δ hq hδ j ≠ mixedRetainedSideFinish f c hc P q δ hq hδ j := by
  obtain ⟨s, t, _, hst, _, hs, ht⟩ :=
    mixedRetainedSideEndpoints_ordered f c hc P q δ hq hδ hcompact hsub hpole hstrip havoid hdisj j
  intro he
  have hne := orderedAffineVertex_adjacent_ne f hcompact c hc j
  exact hst.ne ((AffineMap.lineMap_injective ℝ hne) (hs.symm.trans (he.trans ht)))

include hcompact hsub hpole hstrip havoid hdisj in
theorem injective_mixedRetainedSideArc (j : Fin (affineVertices f).card) :
    Function.Injective (mixedRetainedSideArc f c hc P q δ hq hδ hsub j) := by
  intro s t he
  apply Subtype.ext
  apply AffineMap.lineMap_injective ℝ
    (mixedRetainedSideEndpoints_ne f c hc P q δ hq hδ hcompact hsub hpole hstrip havoid hdisj j)
  simpa only [klein_mixedRetainedSideArc] using congrArg klein he

include hcompact hsub hpole hstrip havoid hdisj in
/-- Compact interval parametrization with its actual continuous inverse on the image. -/
theorem isClosedEmbedding_mixedRetainedSideArc (j : Fin (affineVertices f).card) :
    IsClosedEmbedding (mixedRetainedSideArc f c hc P q δ hq hδ hsub j) :=
  (continuous_mixedRetainedSideArc f c hc P q δ hq hδ hsub j).isClosedEmbedding
    (injective_mixedRetainedSideArc f c hc P q δ hq hδ hcompact hsub
      hpole hstrip havoid hdisj j)

include hcompact hsub hpole hstrip havoid hdisj in
/-- Exact range of the actual continuous injective arc is the SAME actual retained side. -/
theorem range_mixedRetainedSideArc
    (A : Set ℍ) (hcut : A = {x : ℍ | klein x ∈ affineRegion f} \
      ⋃ i : MixedIdealIndex f c hc,
        {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})
    (j : Fin (affineVertices f).card) :
    range (mixedRetainedSideArc f c hc P q δ hq hδ hsub j) = mixedRetainedSide f c hc A j := by
  have hm := klein_mixedRetainedSide_eq_segment f c hc P q δ hq hδ hcompact hsub
    hpole hstrip havoid hdisj A hcut j
  have he (z : ℍ) : klein z ∈ segment ℝ (mixedRetainedSideStart f c hc P q δ hq hδ j)
      (mixedRetainedSideFinish f c hc P q δ hq hδ j) ↔ z ∈ mixedRetainedSide f c hc A j := by
    rw [← hm]
    constructor
    · rintro ⟨w, hw, hwz⟩
      exact klein_injective hwz ▸ hw
    · exact fun hz => ⟨z, hz, rfl⟩
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    apply (he _).mp
    rw [klein_mixedRetainedSideArc]
    exact lineMap_mem_segment ℝ _ _ t.property
  · intro hz
    have hk := (he z).mpr hz
    rw [segment_eq_image_lineMap] at hk
    obtain ⟨t, ht, htz⟩ := hk
    refine ⟨⟨t, ht⟩, klein_injective ?_⟩
    rw [klein_mixedRetainedSideArc]
    exact htz

/-- The entire actual arc lies on a genuine isometric real line for the ORIGINAL
Poincare metric. Its affine Klein parameter is not asserted unit speed. -/
theorem mixedRetainedSideArc_isometric_line (j : Fin (affineVertices f).card) :
    ∃ line : ℝ → ℍ, Isometry line ∧ ∀ t,
      mixedRetainedSideArc f c hc P q δ hq hδ hsub j t ∈ range line := by
  obtain ⟨f, hF, _, _, hpath⟩ := kleinSegment_isometric_line
    (mixedRetainedSideStartPoint f c hc P q δ hq hδ hsub j)
    (mixedRetainedSideFinishPoint f c hc P q δ hq hδ hsub j)
  exact ⟨f, hF, hpath⟩


/-- A finite original corner is a shared ACTUAL endpoint of the two retained side arcs;
no constant corner arc is inserted. The original closing permutation is retained. -/
theorem mixed_finite_corner_retained_endpoints
    (k : Fin (affineVertices f).card) (hk : ‖orderedAffineVertex f c hc k‖ < 1) :
    mixedRetainedSideFinishPoint f c hc P q δ hq hδ hsub
      ((finRotate (affineVertices f).card).symm k) =
        mixedRetainedSideStartPoint f c hc P q δ hq hδ hsub k := by
  apply klein_injective
  rw [klein_mixedRetainedSideFinishPoint, klein_mixedRetainedSideStartPoint]
  simp only [mixedRetainedSideFinish, Equiv.apply_symm_apply, mixedRetainedSideStart,
      dite_eq_right hk.ne]

/-- At an ideal corner the previous side ends exactly at the RIGHT/previous cut,
which is t0 of the true positively oriented horocycle arc. -/
theorem mixed_ideal_corner_previous_endpoint (i : MixedIdealIndex f c hc) :
    mixedRetainedSideFinishPoint f c hc P q δ hq hδ hsub
      ((finRotate (affineVertices f).card).symm i) =
      framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
        (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
        (mixedIdealLeft f c hc i (P i)) (mixedIdealRight f c hc i (P i)) ⟨0, by norm_num⟩ := by
  apply klein_injective
  rw [klein_mixedRetainedSideFinishPoint]
  simp only [framedHorocycleArc, sub_zero, zero_mul, one_mul, add_zero]
  simp only [mixedRetainedSideFinish, Equiv.apply_symm_apply, dite_eq_left i.property]

/-- The next side starts at the LEFT/next cut, t1 of that same true horocycle arc. -/
theorem mixed_ideal_corner_next_endpoint (i : MixedIdealIndex f c hc) :
    mixedRetainedSideStartPoint f c hc P q δ hq hδ hsub i =
      framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
        (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
        (mixedIdealLeft f c hc i (P i)) (mixedIdealRight f c hc i (P i)) ⟨1, by norm_num⟩ := by
  apply klein_injective
  rw [klein_mixedRetainedSideStartPoint]
  simp only [framedHorocycleArc, sub_self, zero_mul, one_mul, zero_add]
  simp only [mixedRetainedSideStart, dite_eq_left i.property]


end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Geometry.HyperbolicModel.FiniteCut
open PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Axial.AxisClassification
open _root_.Topology

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "o" => finiteCutInteriorCoreCenter Δ F z hz hf
local notation "T" => relativePhysicalSupportLines Δ F z hz hf hs hd
local notation "D" => relativeFiniteCutDomain Δ F z hz hf

/-- The ONE original tuple and δ retain every original projection/marked-circle field,
now with actual closed-interval sides, embedded geodesic arcs and true corner joins.
No full-frontier, Jordan disk or finite CW statement is assumed or asserted. -/
theorem exists_actual_relative_retained_side_geometry (σ : ℝ) (hσ : 0 < σ) :
    ∃ G : Finset Γ, 1 ∉ G ∧ ∃ ℓ : (G ⊕ T) → ℂ →ᴬ[ℝ] ℝ,
      ∃ hcenter : klein o ∈ interior (affineRegion ℓ),
      ∃ hclosure : closure (klein '' D) = affineRegion ℓ,
        (∀ a : G, ℓ (.inl a) = kleinComparisonAffine o (a.val • o)) ∧
        (∀ t : T, ∃ c ∈ F, ∃ δ : Δ, t.val = axisLift Δ c δ ∧
          ℓ (.inr t) = centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c δ)) (klein z)) ∧
        3 ≤ (affineVertices ℓ).card ∧
        StrictConvexCycle (orderedAffineVertex ℓ (klein o) hcenter) ∧
        ∃ label : Fin (affineVertices ℓ).card → (G ⊕ T), Function.Injective label ∧
          (∀ i, (ℓ (label i)).contLinear ≠ 0 ∧ affineContact ℓ (label i) =
            segment ℝ (orderedAffineVertex ℓ (klein o) hcenter i)
              (orderedAffineVertex ℓ (klein o) hcenter (finRotate (affineVertices ℓ).card i))) ∧
          ∃ hpoint : ∀ x : ℍ, x ∈ D ↔ klein x ∈ affineRegion ℓ,
          ∃ hsub : affineRegion ℓ ⊆ closedBall (0 : ℂ) 1,
          ∃ hcompact : IsCompact (affineRegion ℓ),
          ∃ H : Quotient (realKleinSideGluingSetoid Γ o ℓ hcenter) ≃ₜ
              (finiteCutQuotientSurface Δ hf F hs hd z hz).Point,
            H = realKleinSideGluingHomeomorph Γ C o ℓ hcenter hpoint
              (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) hclosure hsub hcompact
              (pieceDomain_geodesicallyConvex Δ F z)
              (component_subset_interior_domain Δ F z
                (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf))
              (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) ∧
            (∀ w : realKleinRegion ℓ,
              H (Quotient.mk (realKleinSideGluingSetoid Γ o ℓ hcenter) w) =
                (finiteCutQuotientSurface Δ hf F hs hd z hz).project
                  ((realKleinDomainHomeomorph Γ C o ℓ hpoint).symm w).val) ∧
            (∀ i, (∃ t : T, label i = .inr t) →
              let p := orderedAffineVertex ℓ (klein o) hcenter
              let next := finRotate (affineVertices ℓ).card
              segment ℝ (p i) (p (next i)) ⊆ klein '' (frontier C ∩ D) ∧
              segment ℝ (p i) (p (next i)) ⊆
                klein '' relativeFiniteCutCoreLift Δ F z hz hf ∧
              ‖p i‖ < 1 ∧ ‖p (next i)‖ < 1) ∧
            (∀ q : Quotient (realKleinSideGluingSetoid Γ o ℓ hcenter),
              q ∈ kleinMarkedFreeSideBoundary Γ o ℓ hcenter (fun i => ∃ t : T, label i = .inr t) ↔
                H q ∈ boundary Γ C) ∧
            ∃ (γ : MixedIdealIndex ℓ (klein o) hcenter → Γ)
      (P : MixedIdealIndex ℓ (klein o) hcenter → SL(2, ℝ))
      (q Y : MixedIdealIndex ℓ (klein o) hcenter → ℝ),
      (∀ i, γ i ∈ relativeMeetingPrimitiveFinset Δ F z hz hf hs hd ∧
        γ i ∈ primitiveParabolics Γ ∧ q i ≠ 0 ∧
        (inFrame (P i) (γ i) = unipotent (q i) ∨
          inFrame (P i) (γ i) = -unipotent (q i)) ∧
        orderedAffineVertex ℓ (klein o) hcenter i =
          kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I) ∧
      (∀ i, 0 < Y i ∧ mixedIdealLeft ℓ (klein o) hcenter i (P i) <
        mixedIdealRight ℓ (klein o) hcenter i (P i) ∧
        ∀ x : ℍ, Y i < ((P i)⁻¹ • x).im →
          (x ∈ D ↔ mixedIdealLeft ℓ (klein o) hcenter i (P i) ≤ ((P i)⁻¹ • x).re ∧
            ((P i)⁻¹ • x).re ≤ mixedIdealRight ℓ (klein o) hcenter i (P i))) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < σ ∧ δ < finiteCutCoreDepth Δ F z hz ∧ δ < 1 / 8 ∧
        (∀ i, Y i < actualHorocycleHeight (q i) δ) ∧
        (∀ i, ∀ x : ℍ, actualHorocycleHeight (q i) δ ≤ ((P i)⁻¹ • x).im →
          (x ∈ D ↔ mixedIdealLeft ℓ (klein o) hcenter i (P i) ≤ ((P i)⁻¹ • x).re ∧
            ((P i)⁻¹ • x).re ≤ mixedIdealRight ℓ (klein o) hcenter i (P i))) ∧
        (∀ i, Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
          (mixedIdealForbidden ℓ (klein o) hcenter i)) ∧
        Pairwise (fun i j =>
          Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
            (actualClosedCuspCap (P j) (actualHorocycleHeight (q j) δ))) ∧
        D ∩ (OrbitSurface.projection Γ ⁻¹' deepParabolicTruncation Γ δ) =
          D \ ⋃ i : MixedIdealIndex ℓ (klein o) hcenter,
            {x : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • x).im} ∧
        (∀ hδn : 0 < δ, ∀ hδen : δ ≤ finiteCutCoreDepth Δ F z hz,
          IsCompact (relativeFiniteCutTruncatedDomain Δ F z hz hf δ) ∧
          IsQuotientMap (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδn hδen) ∧
          (∀ x : relativeFiniteCutTruncatedDomain Δ F z hz hf δ,
            x.val ∈ frontier C →
              (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδn hδen x).val.val =
                OrbitSurface.projection Γ x.val) ∧
          ∀ c : ParabolicCuspClass Γ, ∀ u : AddCircle (cuspClassShift Γ c),
            ∃ x : relativeFiniteCutTruncatedDomain Δ F z hz hf δ,
              (relativeTruncatedCoreProjection Δ F z hz hf hs hd δ x).val =
                finiteCutDepthHorocycle Δ F z hz hf hs hd δ hδn hδen c u ∧
              (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδn hδen x).val =
                finiteCutDepthHorocycle Δ F z hz hf hs hd (finiteCutCoreDepth Δ F z hz)
                  (finiteCutCoreDepth_pos Δ F z hz) le_rfl c u) ∧
        (∀ hqn : ∀ i, q i ≠ 0, ∀ hδn : 0 < δ,
          (∀ j : Fin (affineVertices ℓ).card,
            ‖mixedRetainedSideStart ℓ (klein o) hcenter P q δ hqn hδn j‖ < 1 ∧
            ‖mixedRetainedSideFinish ℓ (klein o) hcenter P q δ hqn hδn j‖ < 1 ∧
            (∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧
              mixedRetainedSideStart ℓ (klein o) hcenter P q δ hqn hδn j =
                AffineMap.lineMap (orderedAffineVertex ℓ (klein o) hcenter j)
                  (orderedAffineVertex ℓ (klein o) hcenter (finRotate (affineVertices ℓ).card
                      j)) s ∧
              mixedRetainedSideFinish ℓ (klein o) hcenter P q δ hqn hδn j =
                AffineMap.lineMap (orderedAffineVertex ℓ (klein o) hcenter j)
                  (orderedAffineVertex ℓ (klein o) hcenter (finRotate (affineVertices ℓ).card
                      j)) t) ∧
            IsClosedEmbedding (mixedRetainedSideArc ℓ (klein o) hcenter P q δ hqn hδn hsub j) ∧
            range (mixedRetainedSideArc ℓ (klein o) hcenter P q δ hqn hδn hsub j) =
              mixedRetainedSide ℓ (klein o) hcenter (relativeFiniteCutTruncatedDomain Δ F z hz
                  hf δ) j ∧
            klein '' mixedRetainedSide ℓ (klein o) hcenter (relativeFiniteCutTruncatedDomain Δ F
                z hz hf δ) j =
              segment ℝ (mixedRetainedSideStart ℓ (klein o) hcenter P q δ hqn hδn j)
                (mixedRetainedSideFinish ℓ (klein o) hcenter P q δ hqn hδn j)) ∧
          (∀ k : Fin (affineVertices ℓ).card, ‖orderedAffineVertex ℓ (klein o) hcenter k‖ < 1 →
            mixedRetainedSideFinishPoint ℓ (klein o) hcenter P q δ hqn hδn hsub
              ((finRotate (affineVertices ℓ).card).symm k) =
                mixedRetainedSideStartPoint ℓ (klein o) hcenter P q δ hqn hδn hsub k) ∧
          ∀ i : MixedIdealIndex ℓ (klein o) hcenter,
            mixedRetainedSideFinishPoint ℓ (klein o) hcenter P q δ hqn hδn hsub
              ((finRotate (affineVertices ℓ).card).symm i) =
              framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
                (actualHorocycleHeight_pos (q i) δ (hqn i) hδn)
                (mixedIdealLeft ℓ (klein o) hcenter i (P i))
                (mixedIdealRight ℓ (klein o) hcenter i (P i)) ⟨0, by norm_num⟩ ∧
            mixedRetainedSideStartPoint ℓ (klein o) hcenter P q δ hqn hδn hsub i =
              framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
                (actualHorocycleHeight_pos (q i) δ (hqn i) hδn)
                (mixedIdealLeft ℓ (klein o) hcenter i (P i))
                (mixedIdealRight ℓ (klein o) hcenter i (P i)) ⟨1, by norm_num⟩) ∧
        ∀ i : MixedIdealIndex ℓ (klein o) hcenter, ∀ hq : q i ≠ 0, ∀ hδ : 0 < δ,
          let A := framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
            (actualHorocycleHeight_pos (q i) δ hq hδ)
            (mixedIdealLeft ℓ (klein o) hcenter i (P i))
            (mixedIdealRight ℓ (klein o) hcenter i (P i))
          IsClosedEmbedding A ∧
            range A = D ∩ {x : ℍ | ((P i)⁻¹ • x).im = actualHorocycleHeight (q i) δ} ∧
            ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → A t ∈ interior D := by
  obtain ⟨G, hG, ℓ, hcenter, hclosure, hseam, hphysical, hn, hcycle,
    label, hlabelInj, hlabel, hpoint, hsub, hcompact, H, hH, htriangle, hfinite, hpair,
    γ, P, q, Y, hframe, hY, δ, hδp, hδσ, hδe, hδsmall, hhigh, hstrip, havoid,
    hdisj, hcut, hcore, harcs⟩ := exists_actual_joint_truncated_core_geometry
      Δ F z hz hf hs hd σ hσ
  refine ⟨G, hG, ℓ, hcenter, hclosure, hseam, hphysical, hn, hcycle,
    label, hlabelInj, hlabel, hpoint, hsub, hcompact, H, hH, htriangle, hfinite, hpair,
    γ, P, q, Y, hframe, hY, δ, hδp, hδσ, hδe, hδsmall, hhigh, hstrip, havoid,
    hdisj, hcut, hcore, ?_, harcs⟩
  intro hqn hδn
  have hD : D = {x : ℍ | klein x ∈ affineRegion ℓ} := Set.ext hpoint
  have hcutMixed : relativeFiniteCutTruncatedDomain Δ F z hz hf δ =
      {x : ℍ | klein x ∈ affineRegion ℓ} \
        ⋃ i : MixedIdealIndex ℓ (klein o) hcenter,
          {x : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • x).im} := by
    change D ∩ (OrbitSurface.projection Γ ⁻¹' deepParabolicTruncation Γ δ) = _
    rw [hcut, hD]
  have hstripMixed (i : MixedIdealIndex ℓ (klein o) hcenter) (x : ℍ)
      (hx : actualHorocycleHeight (q i) δ ≤ ((P i)⁻¹ • x).im) :
      klein x ∈ affineRegion ℓ ↔
        mixedIdealLeft ℓ (klein o) hcenter i (P i) ≤ ((P i)⁻¹ • x).re ∧
          ((P i)⁻¹ • x).re ≤ mixedIdealRight ℓ (klein o) hcenter i (P i) :=
    (hpoint x).symm.trans (hstrip i x hx)
  have hpole (i : MixedIdealIndex ℓ (klein o) hcenter) := (hframe i).2.2.2.2
  refine ⟨?_, mixed_finite_corner_retained_endpoints ℓ (klein o) hcenter P q δ hqn hδn hsub,
    fun i => ⟨mixed_ideal_corner_previous_endpoint ℓ (klein o) hcenter P q δ hqn hδn hsub i,
      mixed_ideal_corner_next_endpoint ℓ (klein o) hcenter P q δ hqn hδn hsub i⟩⟩
  intro j
  have hnorm := mixedRetainedSideEndpoints_norm_lt_one ℓ (klein o) hcenter P q δ hqn hδn hsub j
  exact ⟨hnorm.1, hnorm.2,
    mixedRetainedSideEndpoints_ordered ℓ (klein o) hcenter P q δ hqn hδn hcompact hsub
      hpole hstripMixed havoid hdisj j,
    isClosedEmbedding_mixedRetainedSideArc ℓ (klein o) hcenter P q δ hqn hδn hcompact hsub
      hpole hstripMixed havoid hdisj j,
    range_mixedRetainedSideArc ℓ (klein o) hcenter P q δ hqn hδn hcompact hsub
      hpole hstripMixed havoid hdisj _ hcutMixed j,
    klein_mixedRetainedSide_eq_segment ℓ (klein o) hcenter P q δ hqn hδn hcompact hsub
      hpole hstripMixed havoid hdisj _ hcutMixed j⟩

end WP.Geometry.HyperbolicModel.FiniteCut
