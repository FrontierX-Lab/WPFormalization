import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereLeafTimeLimit

/-! The contour time of an actual abscissa is the generalized inverse of
the increasing red-boundary abscissa. Borel measurability uses the countable
rational contour times and does not require a measurable inverse as input. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory ProbabilityTheory
open scoped unitInterval UpperHalfPlane

namespace WP.V5.Brownian

/-- The contour-time readout of the leftmost actual developed abscissa. -/
def developedContourTime (abscissa : I → ℝ) (x : ℝ) : I :=
  sSup {t | abscissa t ≤ x}

theorem developedContourTime_inverse {abscissa : I → ℝ} (hA : StrictMono abscissa) (t : I) :
    developedContourTime abscissa (abscissa t) = t := by
  apply le_antisymm
  · apply sSup_le
    exact fun u hu => hA.le_iff_le.mp hu
  · apply le_sSup
    change abscissa t ≤ abscissa t
    exact le_rfl

private theorem measurable_developedContourTime_real {Ω : Type*} [MeasurableSpace Ω]
    (abscissa : Ω → I → ℝ) (hA : ∀ ω, Monotone (abscissa ω))
    (hM : ∀ t : I, Measurable (fun ω => abscissa ω t)) :
    Measurable (fun p : Ω × ℝ => (developedContourTime (abscissa p.1) p.2 : ℝ)) := by
  apply measurable_of_Ioi
  intro a
  let read (p : Ω × ℝ) : I := developedContourTime (abscissa p.1) p.2
  change MeasurableSet {p : Ω × ℝ | a < (read p : ℝ)}
  by_cases hLo : 0 ≤ a
  · by_cases hHi : a ≤ 1
    · let ar : I := ⟨a,hLo,hHi⟩
      let RationalTimes := {r : ℚ // (r : ℝ) ∈ Icc (0 : ℝ) 1}
      let time (r : RationalTimes) : I := ⟨r.val,r.property⟩
      have hCriterion : {p : Ω × ℝ | a < (read p : ℝ)} =
          ⋃ r : RationalTimes, {p | a < (r.val : ℝ) ∧ abscissa p.1 (time r) ≤ p.2} := by
        ext p
        rw [mem_iUnion]
        constructor
        · intro hp
          have hp' : ar < read p := hp
          obtain ⟨t,ht,hlt⟩ := lt_sSup_iff.mp hp'
          have ht' : a < (t : ℝ) := hlt
          obtain ⟨q,haq,hqt⟩ := exists_rat_btwn ht'
          let r : RationalTimes := ⟨q,hLo.trans haq.le,hqt.le.trans t.property.2⟩
          have hLt : time r ≤ t := hqt.le
          exact ⟨r,haq,(hA p.1 hLt).trans ht⟩
        · rintro ⟨r,hr,hB⟩
          have hr' : time r ≤ read p := le_sSup hB
          exact (show a < (time r : ℝ) from hr).trans_le (show (time r : ℝ) ≤ (read p : ℝ) from hr')
      rw [hCriterion]
      apply MeasurableSet.iUnion
      intro r
      by_cases hr : a < (r.val : ℝ)
      · have hA' : Measurable (fun p : Ω × ℝ => abscissa p.1 (time r)) :=
          (hM (time r)).comp measurable_fst
        simpa only [hr,true_and] using measurableSet_le hA' measurable_snd
      · simp [hr]
    · have hSet : {p : Ω × ℝ | a < (read p : ℝ)} = ∅ := by
        ext p
        exact iff_false_intro (not_lt_of_ge ((read p).property.2.trans (le_of_not_ge hHi)))
      rw [hSet]
      exact MeasurableSet.empty
  · have hSet : {p : Ω × ℝ | a < (read p : ℝ)} = univ := by
      ext p
      exact iff_true_intro ((lt_of_not_ge hLo).trans_le (read p).property.1)
    rw [hSet]
    exact MeasurableSet.univ

/-- Borel dependence of the literal contour-time inverse on the sample and
its developed horizontal coordinate. -/
theorem measurable_developedContourTime {Ω : Type*} [MeasurableSpace Ω]
    (abscissa : Ω → I → ℝ) (hA : ∀ ω, Monotone (abscissa ω))
    (hM : ∀ t : I, Measurable (fun ω => abscissa ω t)) :
    Measurable (fun p : Ω × ℝ => developedContourTime (abscissa p.1) p.2) :=
  (measurable_developedContourTime_real abscissa hA hM).subtype_mk

/-- With the actual developed-coordinate section, the unrounded contour
readout plugs directly into the original normalized full-area kernel. -/
theorem developed_fullAreaContourTimeKernel_isMarkov {Ω : Type*} [MeasurableSpace Ω]
    (Γ : Ω → WP.V5.Local.Representation.CofiniteSurfaceGroup) (hΓ : Measurable Γ)
    (abscissa : Ω → I → ℝ) (hA : ∀ ω, Monotone (abscissa ω))
    (hM : ∀ t : I, Measurable (fun ω => abscissa ω t))
    (developedCoordinate : Ω × ℍ → ℝ) (hC : Measurable developedCoordinate) :
    IsMarkovKernel (fullAreaContourTimeKernel Γ hΓ
      (fun p => developedContourTime (abscissa p.1) (developedCoordinate p))) :=
  fullAreaContourTimeKernel_isMarkov Γ hΓ _
    ((measurable_developedContourTime abscissa hA hM).comp (measurable_fst.prodMk hC))

end WP.V5.Brownian
