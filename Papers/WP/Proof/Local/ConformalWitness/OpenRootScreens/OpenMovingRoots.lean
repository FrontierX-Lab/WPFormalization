import Papers.WP.Proof.Local.ConformalWitness.OpenRootScreens.EndpointContacts

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.OpenRootScreens

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WindowGroup WP.V5.Local.TupleIntegral
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ChordScreen
open WP.V5.Local.ConformalWitness.RootedGeodesics WP.V5.Local.ConformalWitness.ShortNetwork
open WP.Topology.StandardOrientable

/-- WHOLE actual moving-root projected fibers, on the SAME original quotient. -/
def movingGood (Gamma : SurfaceGroup) (a b : PSL2) (x : ℍ) : Prop :=
  (∀ s t : unitInterval, projection Gamma (movingChord a x s) = projection Gamma (movingChord a x t) →
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
  (∀ s t : unitInterval, projection Gamma (movingChord b x s) = projection Gamma (movingChord b x t) →
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
  ∀ s t : unitInterval, projection Gamma (movingChord a x s) = projection Gamma (movingChord b x t) →
    (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)

/-- The original actual power calculation resolves EVERY allowed self word. -/
theorem moving_self_fibers_of_words (Gamma : SurfaceGroup) (a : PSL2)
    (c : ℝ → ℍ) (hc : Isometry c) (P : ℝ) (hp : 0 < P)
    (ht : ∀ r : ℝ, a • c r = c (r + P)) (x : ℍ)
    (hw : ∀ g ∈ Gamma.val.group, movingContact a a g x → g = 1 ∨ g = a ∨ g = a⁻¹) :
    ∀ s t : unitInterval, projection Gamma (movingChord a x s) = projection Gamma (movingChord a x t) →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  intro s t he
  obtain ⟨g, hg⟩ := (projection_eq_iff Gamma _ _).mp he
  change (g : PSL2) • movingChord a x s = movingChord a x t at hg
  rcases hw g g.property ⟨s, t, hg⟩ with h | h | h
  · apply positive_axis_chord_power_fibers a c hc P hp ht x s t 0
    simpa only [movingChord, zpow_zero, h, one_smul] using hg
  · apply positive_axis_chord_power_fibers a c hc P hp ht x s t 1
    simpa only [movingChord, zpow_one, h] using hg
  · apply positive_axis_chord_power_fibers a c hc P hp ht x s t (-1)
    simpa only [movingChord, zpow_neg_one, h] using hg

theorem moving_cross_fibers_of_words (Gamma : SurfaceGroup) (a b : PSL2) (x : ℍ)
    (hcorn : signedCorners a b x)
    (hw : ∀ g ∈ Gamma.val.group, movingContact a b g x →
      g = 1 ∨ g = b ∨ g = a⁻¹ ∨ g = b * a⁻¹) :
    ∀ s t : unitInterval, projection Gamma (movingChord a x s) = projection Gamma (movingChord b x t) →
      (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  intro s t he
  obtain ⟨g, hg⟩ := (projection_eq_iff Gamma _ _).mp he
  exact cross_endpoint_contact_fibers a b g x hcorn s t (hw g g.property ⟨s, t, hg⟩) hg

/-- Genuine local stability at the original root. ALL deck contacts are
controlled through ONE actual finite FULL window on an actual compact root
ball; exact adjacent power contacts and four endpoint words are proved. -/
theorem exists_open_movingGood (Gamma : SurfaceGroup) (a b : PSL2)
    (ha : a ∈ Gamma.val.group) (hb : b ∈ Gamma.val.group)
    (c d : ℝ → ℍ) (hc : Isometry c) (hd : Isometry d) (P Q : ℝ) (hp : 0 < P) (hq : 0 < Q)
    (htc : ∀ r : ℝ, a • c r = c (r + P)) (htd : ∀ r : ℝ, b • d r = d (r + Q))
    (hfa : parameterFibers Gamma selfAllowed a a) (hfb : parameterFibers Gamma selfAllowed b b)
    (hfc : parameterFibers Gamma crossAllowed a b) (hcorn : signedCorners a b UpperHalfPlane.I) :
    ∃ U : Set ℍ, IsOpen U ∧ UpperHalfPlane.I ∈ U ∧ ∀ x ∈ U, movingGood Gamma a b x := by
  classical
  obtain ⟨N, hN⟩ := exists_moving_contact_window Gamma a b
    (Metric.closedBall UpperHalfPlane.I 1) (isCompact_closedBall UpperHalfPlane.I 1)
  let T := (actualFullWindow Gamma N).atoms
  let Ba := T.filter (fun g => g ≠ 1 ∧ g ≠ a ∧ g ≠ a⁻¹)
  let Bb := T.filter (fun g => g ≠ 1 ∧ g ≠ b ∧ g ≠ b⁻¹)
  let Bc := T.filter (fun g => g ≠ 1 ∧ g ≠ b ∧ g ≠ a⁻¹ ∧ g ≠ b * a⁻¹)
  let Sa : Set ℍ := ⋂ g ∈ Ba, {x | ¬movingContact a a g x}
  let Sb : Set ℍ := ⋂ g ∈ Bb, {x | ¬movingContact b b g x}
  let Sc : Set ℍ := ⋂ g ∈ Bc, {x | ¬movingContact a b g x}
  have hoA : IsOpen Sa := isOpen_biInter_finset (fun g _ => (isClosed_movingContact a a g).isOpen_compl)
  have hoB : IsOpen Sb := isOpen_biInter_finset (fun g _ => (isClosed_movingContact b b g).isOpen_compl)
  have hoC : IsOpen Sc := isOpen_biInter_finset (fun g _ => (isClosed_movingContact a b g).isOpen_compl)
  have hIA : UpperHalfPlane.I ∈ Sa := by
    apply mem_iInter.mpr
    intro g
    apply mem_iInter.mpr
    intro hg hcontact
    have hgf := Finset.mem_filter.mp hg
    have hgG := ((mem_actualFullWindow Gamma N g).mp hgf.1).1
    rcases self_contact_word Gamma ha hgG hfa hcontact with h | h | h
    · exact hgf.2.1 h
    · exact hgf.2.2.1 h
    · exact hgf.2.2.2 h
  have hIB : UpperHalfPlane.I ∈ Sb := by
    apply mem_iInter.mpr
    intro g
    apply mem_iInter.mpr
    intro hg hcontact
    have hgf := Finset.mem_filter.mp hg
    have hgG := ((mem_actualFullWindow Gamma N g).mp hgf.1).1
    rcases self_contact_word Gamma hb hgG hfb hcontact with h | h | h
    · exact hgf.2.1 h
    · exact hgf.2.2.1 h
    · exact hgf.2.2.2 h
  have hIC : UpperHalfPlane.I ∈ Sc := by
    apply mem_iInter.mpr
    intro g
    apply mem_iInter.mpr
    intro hg hcontact
    have hgf := Finset.mem_filter.mp hg
    have hgG := ((mem_actualFullWindow Gamma N g).mp hgf.1).1
    rcases cross_contact_word Gamma ha hb hgG hfc hcontact with h | h | h | h
    · exact hgf.2.1 h
    · exact hgf.2.2.1 h
    · exact hgf.2.2.2.1 h
    · exact hgf.2.2.2.2 h
  let U := Metric.ball UpperHalfPlane.I 1 ∩ {x | signedCorners a b x} ∩ Sa ∩ Sb ∩ Sc
  refine ⟨U, (((Metric.isOpen_ball.inter (isOpen_signedCorners a b)).inter hoA).inter hoB).inter hoC,
    ⟨⟨⟨⟨by simp, hcorn⟩, hIA⟩, hIB⟩, hIC⟩, ?_⟩
  intro x hx
  obtain ⟨⟨⟨⟨hxBall, hxCorner⟩, hxSa⟩, hxSb⟩, hxSc⟩ := hx
  have hxX : x ∈ Metric.closedBall UpperHalfPlane.I 1 := Metric.ball_subset_closedBall hxBall
  refine ⟨moving_self_fibers_of_words Gamma a c hc P hp htc x ?_,
    moving_self_fibers_of_words Gamma b d hd Q hq htd x ?_,
    moving_cross_fibers_of_words Gamma a b x hxCorner ?_⟩
  · intro g hg hcontact
    by_contra hw
    have hgT : g ∈ T := hN x hxX g hg (Or.inr (Or.inl hcontact))
    have hgB : g ∈ Ba := Finset.mem_filter.mpr ⟨hgT, by simpa only [not_or] using hw⟩
    exact (mem_iInter.mp (mem_iInter.mp hxSa g) hgB) hcontact
  · intro g hg hcontact
    by_contra hw
    have hgT : g ∈ T := hN x hxX g hg (Or.inr (Or.inr hcontact))
    have hgB : g ∈ Bb := Finset.mem_filter.mpr ⟨hgT, by simpa only [not_or] using hw⟩
    exact (mem_iInter.mp (mem_iInter.mp hxSb g) hgB) hcontact
  · intro g hg hcontact
    by_contra hw
    have hgT : g ∈ T := hN x hxX g hg (Or.inl hcontact)
    have hgB : g ∈ Bc := Finset.mem_filter.mpr ⟨hgT, by simpa only [not_or] using hw⟩
    exact (mem_iInter.mp (mem_iInter.mp hxSc g) hgB) hcontact

/-- SAME original compact actual handle gives true nonempty OPEN moving-root
witnesses on a literal actual reframe, retaining its actual two endpoints. -/
theorem actual_handle_open_moving_chords (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (K : Set (OrbitSurface Gamma)) (_hK : IsCompact K)
      (_E : PairModel K {p | p.val ∈ frontier K} 1 1),
      ∃ (h a b : PSL2) (U : Set ℍ),
        a ∈ (reframedSurface Gamma h).val.group ∧ b ∈ (reframedSurface Gamma h).val.group ∧
        alternatingRays ![a, b] ∧ IsOpen U ∧ UpperHalfPlane.I ∈ U ∧
        ∀ x ∈ U, movingGood (reframedSurface Gamma h) a b x := by
  let := nativeMetric Gamma
  intro K hK E
  obtain ⟨l, hd, hf, u, v, _, _, _, _, _, _, _, _, _, _, hroot⟩ :=
    actual_handle_rooted_geodesic_pair Gamma K hK E
  let := hd
  let := hf
  obtain ⟨s, t, delta, hc0, hd0, hci, hdi, hmem0, hmem1, htrans0, htrans1, hu, hv, hcross⟩ := hroot
  let h := modelFrame (u.axis s, 0)
  let a := framedDeck Gamma l h 1 u
  let b := framedDeck Gamma l h delta⁻¹ v
  let c := framedAxis Gamma l h 1 u s
  let d := framedAxis Gamma l h delta⁻¹ v t
  let Lambda := reframedSurface Gamma h
  have hfa := axis_chord_self_fibers Lambda a c hci u.period u.period_pos hc0 htrans0 hu
  have hfb := axis_chord_self_fibers Lambda b d hdi v.period v.period_pos hd0 htrans1 hv
  have hfc := axis_chord_cross_fibers Lambda a b c d hci hdi u.period v.period u.period_pos v.period_pos
    hc0 hd0 htrans0 htrans1 hcross
  obtain ⟨ha, hai, hopA⟩ := positive_axis_opposite_rays a c hci u.period u.period_pos hc0 htrans0
  obtain ⟨hb, hbi, hopB⟩ := positive_axis_opposite_rays b d hdi v.period v.period_pos hd0 htrans1
  have hr := alternatingRays_of_opposite Lambda a b hmem1 ha hai hb hbi hopA hopB hfc
  obtain ⟨U, hUo, hUI, hUg⟩ := exists_open_movingGood Lambda a b hmem0 hmem1 c d hci hdi
    u.period v.period u.period_pos v.period_pos htrans0 htrans1 hfa hfb hfc (signedCorners_at_I a b hr hopA hopB)
  exact ⟨h, a, b, U, hmem0, hmem1, hr, hUo, hUI, hUg⟩

end WP.V5.Local.ConformalWitness.OpenRootScreens
