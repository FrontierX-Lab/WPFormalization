import Papers.WP.Proof.Local.ConformalWitness.ChordGerms.FramedChords

/-! Exact whole-point transport of original geodesic chords. -/

noncomputable section
open Set Topology Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ChordGerms

open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.ConvexDomain

/-- The original affine Klein parameter is injective for distinct endpoints. -/
theorem chord_injective {p q : ℍ} (hne : p ≠ q) :
    Function.Injective (kleinSegment p q) := by
  have hk : klein p ≠ klein q := fun h => hne (klein_injective h)
  intro s t he
  apply Subtype.ext
  apply AffineMap.lineMap_injective ℝ hk
  simpa only [klein_kleinSegment, AffineMap.lineMap_apply_module] using congrArg klein he

/-- A specified normalized line gives the WHOLE original chord interval,
not just containment in its full line. -/
theorem framed_chord_range (P : SL(2, ℝ)) (x y : ℝ) (hne : x ≠ y) :
    conjugateAxis P '' uIcc x y =
      range (kleinSegment (conjugateAxis P x) (conjugateAxis P y)) := by
  let p := conjugateAxis P x
  let q := conjugateAxis P y
  have hpq : p ≠ q := fun h => hne ((isometry_conjugateAxis P).injective h)
  obtain ⟨Q, ⟨s, hs⟩, ⟨t, ht⟩, hpath⟩ := exists_chord_frame p q
  have hst : s ≠ t := by
    intro he
    exact hpq (hs.symm.trans ((congrArg (conjugateAxis Q) he).trans ht))
  have hsub : range (conjugateAxis Q) ⊆ range (conjugateAxis P) :=
    geodesicLine_subset_of_two_points Q P hst
      ⟨x, hs.symm⟩ ⟨y, ht.symm⟩
  let e := (isometry_conjugateAxis P).isometryEquivOnRange
  let k (u : unitInterval) : range (conjugateAxis P) :=
    ⟨kleinSegment p q u, hsub (hpath u)⟩
  have hk : Continuous k :=
    ((continuous_kleinSegment p).comp (continuous_const.prodMk continuous_id)).subtype_mk _
  let f : unitInterval → ℝ := fun u => e.symm (k u)
  have hc : Continuous f := e.symm.continuous.comp hk
  have he (u : unitInterval) : conjugateAxis P (f u) = kleinSegment p q u :=
    congrArg Subtype.val (e.apply_symm_apply (k u))
  have hi : Function.Injective f := by
    intro u v huv
    apply chord_injective hpq
    exact (he u).symm.trans ((congrArg (conjugateAxis P) huv).trans (he v))
  have hf0 : f 0 = x := (isometry_conjugateAxis P).injective
    ((he 0).trans (kleinSegment_zero p q))
  have hf1 : f 1 = y := (isometry_conjugateAxis P).injective
    ((he 1).trans (kleinSegment_one p q))
  conv_lhs => rw [← hf0, ← hf1]
  apply subset_antisymm
  · rintro z ⟨r, hr, rfl⟩
    have hm : r ∈ range f := (isPreconnected_range hc).ordConnected.uIcc_subset
      (mem_range_self 0) (mem_range_self 1) hr
    obtain ⟨u, rfl⟩ := hm
    exact ⟨u, (he u).symm⟩
  · rintro z ⟨u, rfl⟩
    refine ⟨f u, ?_, he u⟩
    rcases hc.strictMono_of_inj_boundedOrder' hi with hm | hm
    · rw [uIcc_of_le (hm.monotone (show (0 : unitInterval) ≤ 1 from bot_le))]
      exact ⟨hm.monotone bot_le, hm.monotone le_top⟩
    · rw [uIcc_of_ge (hm.antitone (show (0 : unitInterval) ≤ 1 from bot_le))]
      exact ⟨hm.antitone le_top, hm.antitone bot_le⟩

/-- Every actual PSL element transports the complete original chord image.
The single matrix representative is not a freeness assumption on an SL group. -/
theorem chord_image_smul (g : PSL2) (p q : ℍ) :
    (fun z : ℍ => g • z) '' range (kleinSegment p q) =
      range (kleinSegment (g • p) (g • q)) := by
  by_cases hpq : p = q
  · subst q
    change (fun z : ℍ => g • z) '' range (fun t : unitInterval => kleinSegment p p t) =
      range (fun t : unitInterval => kleinSegment (g • p) (g • p) t)
    simp only [kleinSegment_same, range_const, image_singleton]
  obtain ⟨P, ⟨x, hx⟩, ⟨y, hy⟩, _⟩ := exists_chord_frame p q
  have hxy : x ≠ y := fun h => hpq (hx.symm.trans ((congrArg (conjugateAxis P) h).trans hy))
  have hsource := framed_chord_range P x y hxy
  rw [hx, hy] at hsource
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective g
  have hact (z : ℍ) : A • z = g • z := by
    rw [← hA]
    rfl
  have htarget := framed_chord_range (A * P) x y hxy
  have hm (r : ℝ) : conjugateAxis (A * P) r = g • conjugateAxis P r := by
    change (A * P) • axis r = _
    rw [mul_smul, hact]
    rfl
  have hfun : conjugateAxis (A * P) = (fun r => g • conjugateAxis P r) := funext hm
  rw [← hsource, image_image]
  simpa only [hfun, hx, hy] using htarget

/-- The inverse-translated terminal lift of the original based chord has
exactly the point image of the original inverse chord. -/
theorem inverse_tail_range (a : PSL2) :
    (fun z : ℍ => a⁻¹ • z) '' range (ConformalWitness.BasedLoops.segment a) =
      range (ConformalWitness.BasedLoops.segment a⁻¹) := by
  unfold ConformalWitness.BasedLoops.segment
  rw [chord_image_smul, inv_smul_smul]
  have hr : range (kleinSegment (a⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I) =
      range (kleinSegment UpperHalfPlane.I (a⁻¹ • UpperHalfPlane.I)) := by
    apply subset_antisymm
    · rintro z ⟨t, rfl⟩
      refine ⟨⟨1 - (t : ℝ), by constructor <;> linarith [t.property.1, t.property.2]⟩, ?_⟩
      apply klein_injective
      rw [klein_kleinSegment, klein_kleinSegment]
      module
    · rintro z ⟨t, rfl⟩
      refine ⟨⟨1 - (t : ℝ), by constructor <;> linarith [t.property.1, t.property.2]⟩, ?_⟩
      apply klein_injective
      rw [klein_kleinSegment, klein_kleinSegment]
      module
  exact hr

end WP.V5.Local.ConformalWitness.ChordGerms
