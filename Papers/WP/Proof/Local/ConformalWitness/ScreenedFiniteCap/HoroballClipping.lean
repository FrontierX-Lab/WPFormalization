import Papers.WP.Proof.Geometry.ParabolicCylinderCoordinates

/-! Vertical clipping of the actual disjoint lifted cusp tails preserves
connectedness of the retained region. At a point outside all the tails,
the displacement of the clipping is controlled uniformly by the distance
to that point. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set Filter Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.Geometry.HyperbolicCusps

/-- The whole open horoball in a real SL frame at the given logarithmic height. -/
def framedOpenHoroball (P : SL(2, ℝ)) (t : ℝ) : Set ℍ :=
  {z | t < (cuspCoordinates P z).2}

theorem isOpen_framedOpenHoroball (P : SL(2, ℝ)) (t : ℝ) :
    IsOpen (framedOpenHoroball P t) :=
  isOpen_lt continuous_const (continuous_snd.comp (cuspCoordinates P).continuous)

theorem closure_framedOpenHoroball (P : SL(2, ℝ)) (t : ℝ) :
    closure (framedOpenHoroball P t) = {z | t ≤ (cuspCoordinates P z).2} := by
  let f := Prod.snd ∘ cuspCoordinates P
  have hOpen : IsOpenMap f := isOpenMap_snd.comp (cuspCoordinates P).isOpenMap
  have hCont : Continuous f := continuous_snd.comp (cuspCoordinates P).continuous
  change closure (f ⁻¹' Ioi t) = f ⁻¹' Ici t
  rw [← hOpen.preimage_closure_eq_closure_preimage hCont, closure_Ioi]

/-- Vertical clipping retains the actual horizontal coordinate of the point. -/
def clipHoroball (P : SL(2, ℝ)) (t : ℝ) (z : ℍ) : ℍ :=
  (cuspCoordinates P).symm ((cuspCoordinates P z).1, min t (cuspCoordinates P z).2)

theorem continuous_clipHoroball (P : SL(2, ℝ)) (t : ℝ) :
    Continuous (clipHoroball P t) :=
  (cuspCoordinates P).symm.continuous.comp
    ((continuous_fst.comp (cuspCoordinates P).continuous).prodMk
      (continuous_const.min (continuous_snd.comp (cuspCoordinates P).continuous)))

private theorem clipHoroball_dist_le_dist_outside (P : SL(2, ℝ)) (t : ℝ)
    (z w : ℍ) (hz : z ∈ framedOpenHoroball P t) (hw : w ∉ framedOpenHoroball P t) :
    dist (clipHoroball P t z) z ≤ dist z w := by
  let e := cuspCoordinates P
  have hClip : e (clipHoroball P t z) = ((e z).1, t) := by
    change e (e.symm ((e z).1, min t (e z).2)) = _
    rw [e.apply_symm_apply, min_eq_left (le_of_lt hz)]
  have hRe : (P⁻¹ • z).re = (P⁻¹ • clipHoroball P t z).re :=
    (congrArg Prod.fst hClip).symm
  have hLog : Real.log (P⁻¹ • clipHoroball P t z).im = t := congrArg Prod.snd hClip
  have hDist : dist z (clipHoroball P t z) = (e z).2 - t := by
    rw [← (isometry_smul ℍ P⁻¹).dist_eq, UpperHalfPlane.dist_of_re_eq hRe, Real.dist_eq, hLog]
    exact abs_of_nonneg (sub_nonneg.mpr (le_of_lt hz))
  have hd := UpperHalfPlane.dist_log_im_le (P⁻¹ • z) (P⁻¹ • w)
  rw [(isometry_smul ℍ P⁻¹).dist_eq, Real.dist_eq] at hd
  change |(e z).2 - (e w).2| ≤ dist z w at hd
  have hwLe : (e w).2 ≤ t := le_of_not_gt hw
  rw [dist_comm (clipHoroball P t z), hDist]
  linarith only [hd, le_abs_self ((e z).2 - (e w).2), hwLe]

/-- A preconnected lift remains preconnected after deleting its disjoint
open horoball tails when their whole closed tails are in the lift. The
constructed map keeps the true boundary horocycles and fixes all retained
points. -/
theorem retained_horoball_lift_preconnected {ι : Type*}
    (P : ι → SL(2, ℝ)) (t : ι → ℝ) (C : Set ℍ) (hC : IsPreconnected C)
    (hDis : Pairwise fun i j => Disjoint (framedOpenHoroball (P i) (t i)) (framedOpenHoroball (P j) (t j)))
    (hSub : ∀ i, closure (framedOpenHoroball (P i) (t i)) ⊆ C) :
    IsPreconnected (C \ ⋃ i, framedOpenHoroball (P i) (t i)) := by
  classical
  let B (i : ι) := framedOpenHoroball (P i) (t i)
  let R (z : ℍ) := if h : ∃ i, z ∈ B i then clipHoroball (P h.choose) (t h.choose) z else z
  have hOpen (i : ι) : IsOpen (B i) := isOpen_framedOpenHoroball _ _
  have hEq (i : ι) {z : ℍ} (hz : z ∈ B i) : R z = clipHoroball (P i) (t i) z := by
    let h : ∃ j, z ∈ B j := ⟨i, hz⟩
    have he : h.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hDis hne) h.choose_spec hz
    dsimp only [R]
    rw [dite_eq_left h, he]
  have hFix {z : ℍ} (hz : z ∉ ⋃ i, B i) : R z = z := by
    have h : ¬∃ i, z ∈ B i := fun ⟨i, hi⟩ => hz (mem_iUnion.mpr ⟨i, hi⟩)
    exact dite_eq_right h
  have hOut (z : ℍ) (hz : z ∉ ⋃ i, B i) (y : ℍ) : dist (R y) z ≤ 2 * dist y z := by
    by_cases hy : y ∈ ⋃ i, B i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      have hzI : z ∉ B i := fun h => hz (mem_iUnion.mpr ⟨i, h⟩)
      rw [hEq i hi]
      exact (dist_triangle _ y z).trans (by
        linarith only [clipHoroball_dist_le_dist_outside (P i) (t i) y z hi hzI])
    · rw [hFix hy]
      linarith only [dist_nonneg (x := y) (y := z)]
  have hCont : Continuous R := continuous_iff_continuousAt.mpr fun z => by
    by_cases hz : z ∈ ⋃ i, B i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      apply (continuous_clipHoroball (P i) (t i)).continuousAt.congr_of_eventuallyEq
      filter_upwards [(hOpen i).mem_nhds hi] with y hy
      exact hEq i hy
    · apply Metric.continuousAt_iff.mpr
      intro ε hε
      refine ⟨ε / 2, by positivity, fun y hy => ?_⟩
      rw [hFix hz]
      exact (hOut z hz y).trans_lt (by linarith only [hy])
  have hRetained : R '' C = C \ ⋃ i, B i := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      by_cases hc : z ∈ ⋃ i, B i
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hc
        rw [hEq i hi]
        let y := clipHoroball (P i) (t i) z
        have hyH : (cuspCoordinates (P i) y).2 = t i := by
          change ((cuspCoordinates (P i)) ((cuspCoordinates (P i)).symm
            ((cuspCoordinates (P i) z).1, min (t i) (cuspCoordinates (P i) z).2))).2 = _
          rw [(cuspCoordinates (P i)).apply_symm_apply, min_eq_left (le_of_lt hi)]
        have ho : y ∈ closure (B i) := by
          rw [closure_framedOpenHoroball]
          exact hyH.ge
        refine ⟨hSub i ho, ?_⟩
        rintro hY
        obtain ⟨j, hj⟩ := mem_iUnion.mp hY
        by_cases he : i = j
        · subst j
          exact (not_lt_of_ge hyH.le) hj
        · obtain ⟨w, hwJ, hwI⟩ := mem_closure_iff.mp ho _ (hOpen j) hj
          exact Set.disjoint_left.mp (hDis he) hwI hwJ
      · rw [hFix hc]
        exact ⟨hz, hc⟩
    · rintro z ⟨hz, hn⟩
      exact ⟨z, hz, hFix hn⟩
  rw [← hRetained]
  exact hC.image _ hCont.continuousOn

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
