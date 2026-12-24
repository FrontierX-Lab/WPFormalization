import Papers.WP.Proof.Local.ConformalWitness.ChordScreen.AxisChordRange

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ChordScreen

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.ConformalWitness.ShortNetwork

/-- A TRUE endpoint-fixed interval homeomorphism identifies the original
Klein parameter with the selected original positive axis segment. It is
constructed from two actual embeddings onto the SAME whole point image. -/
theorem exists_axis_chord_homeomorph (a : PSL2) (c : ℝ → ℍ) (hc : Isometry c)
    (P : ℝ) (hp : 0 < P) (h0 : c 0 = UpperHalfPlane.I)
    (ht : ∀ r : ℝ, a • c r = c (r + P)) :
    ∃ e : unitInterval ≃ₜ Icc 0 P,
      e 0 = ⟨0, le_rfl, hp.le⟩ ∧ e 1 = ⟨P, hp.le, le_rfl⟩ ∧
      (∀ t : unitInterval, c (e t) = BasedLoops.segment a t) ∧
      ∀ r : Icc 0 P, BasedLoops.segment a (e.symm r) = c r := by
  have hP : c P = a • UpperHalfPlane.I := by
    simpa only [zero_add, h0] using (ht 0).symm
  have hne : UpperHalfPlane.I ≠ a • UpperHalfPlane.I := by
    intro he
    exact hp.ne (hc.injective (h0.trans (he.trans hP.symm)))
  have hseg : IsEmbedding (BasedLoops.segment a) :=
    ((BasedLoops.continuous_segment.comp (continuous_const.prodMk continuous_id)).isClosedEmbedding
      (segment_injective hne)).isEmbedding
  let Hs := hseg.toHomeomorph
  let Hc := hc.isEmbedding.homeomorphImage (Icc 0 P)
  have hr := positive_axis_based_chord a c hc P hp h0 ht
  let e : unitInterval ≃ₜ Icc 0 P :=
    (Hs.trans (Homeomorph.setCongr hr.symm)).trans Hc.symm
  have hg (t : unitInterval) : c (e t) = BasedLoops.segment a t := by
    exact congrArg Subtype.val (Hc.apply_symm_apply ((Homeomorph.setCongr hr.symm) (Hs t)))
  refine ⟨e, ?_, ?_, hg, ?_⟩
  · apply Subtype.ext
    exact hc.injective ((hg 0).trans ((BasedLoops.segment_zero a).trans h0.symm))
  · apply Subtype.ext
    exact hc.injective ((hg 1).trans ((BasedLoops.segment_one a).trans hP.symm))
  · intro r
    have he := hg (e.symm r)
    simpa only [e.apply_symm_apply] using he.symm

end WP.V5.Local.ConformalWitness.ChordScreen
