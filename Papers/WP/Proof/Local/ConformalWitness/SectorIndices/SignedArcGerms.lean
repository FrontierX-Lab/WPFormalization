import Papers.WP.Proof.Local.ConformalWitness.SectorIndices.CircleCrossCoordinate

/-! Genuine open circle neighborhoods calibrate BOTH signed sides to the
actual coordinate intervals, including the original deleted pole. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.SectorIndices

open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.RibbonOrder

/-- The actual circle arc defined by the old punctured-circle coordinate. -/
def coordinateArc (p : Circle) (J : Set ℝ) : Set Circle :=
  (Subtype.val : PuncturedAt p → Circle) '' ((poleCoordinateHomeomorph p) ⁻¹' J)

theorem mem_coordinateArc_iff (p : Circle) (J : Set ℝ) (w : Circle) :
    w ∈ coordinateArc p J ↔ ∃ hw : w ≠ p,
      poleCoordinateHomeomorph p ⟨w, hw⟩ ∈ J := by
  constructor
  · rintro ⟨q, hq, he⟩
    subst w
    exact ⟨q.property, hq⟩
  · rintro ⟨hw, hJ⟩
    exact ⟨⟨w, hw⟩, hJ, rfl⟩

theorem coordinateArc_isOpen (p : Circle) {J : Set ℝ} (hJ : IsOpen J) :
    IsOpen (coordinateArc p J) := by
  have ho : IsOpen {w : Circle | w ≠ p} := isOpen_compl_singleton
  exact ho.isOpenEmbedding_subtypeVal.isOpenMap _
    (hJ.preimage (poleCoordinateHomeomorph p).continuous)

/-- At every actual nonpole point there is a genuine open circle neighborhood
with the literal local signed-coordinate test, inside any caller coordinate
open G. The factor1+c*u>0 is proved by shrinking, not a new input premise. -/
theorem exists_signed_nonpole_neighborhood (p : Circle) (q : PuncturedAt p)
    (G : Set ℝ) (hG : IsOpen G) (hq : poleCoordinateHomeomorph p q ∈ G) :
    ∃ W : Set Circle, IsOpen W ∧ q.val ∈ W ∧ ∀ w ∈ W, ∃ hw : w ≠ p,
      poleCoordinateHomeomorph p ⟨w, hw⟩ ∈ G ∧
      (0 < complexCross (q.val : ℂ) (w : ℂ) ↔
        poleCoordinateHomeomorph p ⟨w, hw⟩ < poleCoordinateHomeomorph p q) ∧
      (complexCross (q.val : ℂ) (w : ℂ) < 0 ↔
        poleCoordinateHomeomorph p q < poleCoordinateHomeomorph p ⟨w, hw⟩) := by
  let c := poleCoordinateHomeomorph p q
  let J := G ∩ {u : ℝ | 0 < 1 + c * u}
  have hJ : IsOpen J := hG.inter (isOpen_lt continuous_const
    (continuous_const.add (continuous_const.mul continuous_id)))
  have hqc : c ∈ J := by
    change c ∈ G ∧ 0 < 1 + c * c
    exact ⟨hq, add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg c)⟩
  refine ⟨coordinateArc p J, coordinateArc_isOpen p hJ,
    (mem_coordinateArc_iff p J q.val).mpr ⟨q.property, hqc⟩, ?_⟩
  intro w hw
  obtain ⟨hwp, hwu⟩ := (mem_coordinateArc_iff p J w).mp hw
  let d : PuncturedAt p := ⟨w, hwp⟩
  have hsign := pole_inverse_cross_sign p c (poleCoordinateHomeomorph p d) hwu.2
  change (0 < complexCross (((poleCoordinateHomeomorph p).symm
      (poleCoordinateHomeomorph p q)).val : ℂ)
      (((poleCoordinateHomeomorph p).symm (poleCoordinateHomeomorph p d)).val : ℂ) ↔ _) ∧ _ at hsign
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at hsign
  exact ⟨hwp, hwu.1, hsign⟩

/-- The pole also has a genuine open neighborhood selecting the correct
EXTREME coordinate intervals. A compact middle arc is excluded; no assertion
that all circle arcs are convex or shorter than a half circle is used. -/
theorem exists_signed_pole_neighborhood (p : Circle) (x z : ℝ) :
    ∃ W : Set Circle, IsOpen W ∧ p ∈ W ∧ ∀ w ∈ W,
      (0 < complexCross (p : ℂ) (w : ℂ) → w ∈ coordinateArc p (Ioi z)) ∧
      (complexCross (p : ℂ) (w : ℂ) < 0 → w ∈ coordinateArc p (Iio x)) := by
  let L := min x 0 - 1
  let R := max z 0 + 1
  have hLx : L < x := by dsimp only [L]; linarith [min_le_left x (0 : ℝ)]
  have hL0 : L < 0 := by dsimp only [L]; linarith [min_le_right x (0 : ℝ)]
  have hzR : z < R := by dsimp only [R]; linarith [le_max_left z (0 : ℝ)]
  have h0R : 0 < R := by dsimp only [R]; linarith [le_max_right z (0 : ℝ)]
  let f : ℝ → Circle := fun u => ((poleCoordinateHomeomorph p).symm u).val
  have hf : Continuous f := continuous_subtype_val.comp (poleCoordinateHomeomorph p).symm.continuous
  let K := f '' Icc L R
  have hK : IsClosed K := (isCompact_Icc.image hf).isClosed
  have hpK : p ∉ K := by
    rintro ⟨u, _, hu⟩
    exact ((poleCoordinateHomeomorph p).symm u).property hu
  refine ⟨Kᶜ, hK.isOpen_compl, hpK, ?_⟩
  intro w hw
  have hout (hwp : w ≠ p) : poleCoordinateHomeomorph p ⟨w, hwp⟩ ∉ Icc L R := by
    intro hu
    apply hw
    exact ⟨_, hu, congrArg Subtype.val ((poleCoordinateHomeomorph p).symm_apply_apply ⟨w, hwp⟩)⟩
  have hself : complexCross (p : ℂ) (p : ℂ) = 0 := by unfold complexCross; ring
  constructor
  · intro hs
    have hwp : w ≠ p := by intro he; rw [he, hself] at hs; exact lt_irrefl 0 hs
    let d : PuncturedAt p := ⟨w, hwp⟩
    have hd := circleCoord_den_pos (rotateToNorth p d)
    have he := pole_cross_coordinate p d
    rw [he] at hs
    have hu : 0 < poleCoordinateHomeomorph p d := (mul_pos_iff_of_pos_left hd).mp hs
    have houtside : poleCoordinateHomeomorph p d < L ∨ R < poleCoordinateHomeomorph p d := by
      simpa only [mem_Icc, not_and_or, not_le] using hout hwp
    have huz : z < poleCoordinateHomeomorph p d := by
      rcases houtside with h | h
      · exact False.elim (by linarith)
      · exact hzR.trans h
    exact (mem_coordinateArc_iff p (Ioi z) w).mpr ⟨hwp, huz⟩
  · intro hs
    have hwp : w ≠ p := by intro he; rw [he, hself] at hs; exact lt_irrefl 0 hs
    let d : PuncturedAt p := ⟨w, hwp⟩
    have hd := circleCoord_den_pos (rotateToNorth p d)
    have he := pole_cross_coordinate p d
    rw [he] at hs
    have hu : poleCoordinateHomeomorph p d < 0 := by
      by_contra hn
      exact not_le_of_gt hs (mul_nonneg hd.le (le_of_not_gt hn))
    have houtside : poleCoordinateHomeomorph p d < L ∨ R < poleCoordinateHomeomorph p d := by
      simpa only [mem_Icc, not_and_or, not_le] using hout hwp
    have hux : poleCoordinateHomeomorph p d < x := by
      rcases houtside with h | h
      · exact h.trans hLx
      · exact False.elim (by linarith)
    exact (mem_coordinateArc_iff p (Iio x) w).mpr ⟨hwp, hux⟩


/-- The actual four circle points, in measured punctured-circle order. -/
def orderedCirclePoints (p : Circle) (q0 q1 q2 : PuncturedAt p) : Fin 4 → Circle :=
  ![p, q0.val, q1.val, q2.val]

/-- Actual signed LOCAL side neighborhoods at all four original points.
Positive cross goes to interval j-1, negative to interval j. These are
proved coordinate arc memberships, not an assumed rotation interface. -/
theorem exists_four_signed_arc_neighborhoods (p : Circle) (q0 q1 q2 : PuncturedAt p)
    (h01 : poleCoordinateHomeomorph p q0 < poleCoordinateHomeomorph p q1)
    (h12 : poleCoordinateHomeomorph p q1 < poleCoordinateHomeomorph p q2) :
    ∃ W : Fin 4 → Set Circle,
      (∀ j, IsOpen (W j) ∧ orderedCirclePoints p q0 q1 q2 j ∈ W j) ∧
      ∀ j, ∀ w ∈ W j,
        (0 < complexCross (orderedCirclePoints p q0 q1 q2 j : ℂ) (w : ℂ) →
          w ∈ coordinateArc p (WP.V5.Local.ConformalWitness.RootSectors.fourIntervals
            (poleCoordinateHomeomorph p q0) (poleCoordinateHomeomorph p q1)
            (poleCoordinateHomeomorph p q2) (j - 1))) ∧
        (complexCross (orderedCirclePoints p q0 q1 q2 j : ℂ) (w : ℂ) < 0 →
          w ∈ coordinateArc p (WP.V5.Local.ConformalWitness.RootSectors.fourIntervals
            (poleCoordinateHomeomorph p q0) (poleCoordinateHomeomorph p q1)
            (poleCoordinateHomeomorph p q2) j)) := by
  let x := poleCoordinateHomeomorph p q0
  let y := poleCoordinateHomeomorph p q1
  let z := poleCoordinateHomeomorph p q2
  obtain ⟨W0, ho0, hp0, h0⟩ := exists_signed_pole_neighborhood p x z
  obtain ⟨W1, ho1, hp1, h1⟩ := exists_signed_nonpole_neighborhood p q0 (Iio y) isOpen_Iio h01
  obtain ⟨W2, ho2, hp2, h2⟩ := exists_signed_nonpole_neighborhood p q1 (Ioo x z) isOpen_Ioo ⟨h01, h12⟩
  obtain ⟨W3, ho3, hp3, h3⟩ := exists_signed_nonpole_neighborhood p q2 (Ioi y) isOpen_Ioi h12
  refine ⟨![W0, W1, W2, W3], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨ho0, hp0⟩
    · exact ⟨ho1, hp1⟩
    · exact ⟨ho2, hp2⟩
    · exact ⟨ho3, hp3⟩
  · intro j w hw
    fin_cases j
    · change w ∈ W0 at hw
      change (0 < complexCross (p : ℂ) (w : ℂ) → w ∈ coordinateArc p (Ioi z)) ∧
        (complexCross (p : ℂ) (w : ℂ) < 0 → w ∈ coordinateArc p (Iio x))
      exact h0 w hw
    · change w ∈ W1 at hw
      obtain ⟨hwp, hG, hpos, hneg⟩ := h1 w hw
      change (0 < complexCross (q0.val : ℂ) (w : ℂ) → w ∈ coordinateArc p (Iio x)) ∧
        (complexCross (q0.val : ℂ) (w : ℂ) < 0 → w ∈ coordinateArc p (Ioo x y))
      exact ⟨fun hs => (mem_coordinateArc_iff p _ w).mpr ⟨hwp, hpos.mp hs⟩,
        fun hs => (mem_coordinateArc_iff p _ w).mpr ⟨hwp, hneg.mp hs, hG⟩⟩
    · change w ∈ W2 at hw
      obtain ⟨hwp, hG, hpos, hneg⟩ := h2 w hw
      change (0 < complexCross (q1.val : ℂ) (w : ℂ) → w ∈ coordinateArc p (Ioo x y)) ∧
        (complexCross (q1.val : ℂ) (w : ℂ) < 0 → w ∈ coordinateArc p (Ioo y z))
      exact ⟨fun hs => (mem_coordinateArc_iff p _ w).mpr ⟨hwp, hG.1, hpos.mp hs⟩,
        fun hs => (mem_coordinateArc_iff p _ w).mpr ⟨hwp, hneg.mp hs, hG.2⟩⟩
    · change w ∈ W3 at hw
      obtain ⟨hwp, hG, hpos, hneg⟩ := h3 w hw
      change (0 < complexCross (q2.val : ℂ) (w : ℂ) → w ∈ coordinateArc p (Ioo y z)) ∧
        (complexCross (q2.val : ℂ) (w : ℂ) < 0 → w ∈ coordinateArc p (Ioi z))
      exact ⟨fun hs => (mem_coordinateArc_iff p _ w).mpr ⟨hwp, hG, hpos.mp hs⟩,
        fun hs => (mem_coordinateArc_iff p _ w).mpr ⟨hwp, hneg.mp hs⟩⟩

end WP.V5.Local.ConformalWitness.SectorIndices
