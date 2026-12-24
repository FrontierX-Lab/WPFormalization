import Papers.WP.Proof.Local.ConformalWitness.ShortNetwork.UnitChord
import Papers.WP.Proof.Geometry.ClosedConvexGeodesicDomainBoundary

/-! Original Klein chords on actual normalized hyperbolic lines, not merely
an unspecified isometric real line. These frames support exact deck transport. -/

noncomputable section
open Set Topology Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ChordGerms

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicCollar

/-- Every original chord lies on one actual normalized geodesic, including
its two original endpoints. No finite-area or quotient assumption. -/
theorem exists_chord_frame (p q : ℍ) :
    ∃ P : SL(2, ℝ), p ∈ range (conjugateAxis P) ∧ q ∈ range (conjugateAxis P) ∧
      ∀ t : unitInterval, kleinSegment p q t ∈ range (conjugateAxis P) := by
  by_cases hx : p.re = q.re
  · let P := unipotent p.re
    have hline : range (conjugateAxis P) = {z : ℍ | z.re = p.re} := by
      ext z
      constructor
      · rintro ⟨t, rfl⟩
        simp [P, conjugateAxis, unipotent_smul, axis]
      · intro hz
        refine ⟨Real.log z.im, ?_⟩
        apply UpperHalfPlane.ext_re_im
        · simpa [P, conjugateAxis, unipotent_smul, axis] using hz.symm
        · simp [P, conjugateAxis, unipotent_smul, axis, Real.exp_log z.im_pos]
    refine ⟨P, ?_, ?_, ?_⟩
    · rw [hline]
      rfl
    · rw [hline]
      exact hx.symm
    · intro t
      rw [hline]
      apply (kleinVerticalForm_zero_iff p.re _).mp
      rw [klein_kleinSegment, kleinVerticalForm_combo _ _ _ _ _ (by ring)]
      rw [(kleinVerticalForm_zero_iff p.re p).mpr rfl,
        (kleinVerticalForm_zero_iff p.re q).mpr hx.symm]
      ring
  · let c := (q.re ^ 2 + q.im ^ 2 - p.re ^ 2 - p.im ^ 2) / (2 * (q.re - p.re))
    let R := Real.sqrt ((p.re - c) ^ 2 + p.im ^ 2)
    have hc : 2 * (q.re - p.re) * c =
        q.re ^ 2 + q.im ^ 2 - p.re ^ 2 - p.im ^ 2 := by
      dsimp only [c]
      field_simp
    have hpos : 0 < (p.re - c) ^ 2 + p.im ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos p.im_pos)
    have hR : 0 < R := Real.sqrt_pos.mpr hpos
    have hp : (p.re - c) ^ 2 + p.im ^ 2 = R ^ 2 :=
      (Real.sq_sqrt hpos.le).symm
    have hq : (q.re - c) ^ 2 + q.im ^ 2 = R ^ 2 := by nlinarith only [hc, hp]
    let P := endpointFrame (c - R) (c + R) (by linarith)
    have hline : range (conjugateAxis P) =
        {z : ℍ | (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2} := by
      dsimp only [P]
      rw [range_endpointFrame_axis]
      ext z
      simp only [mem_ofPred_eq]
      constructor <;> intro h <;> nlinarith only [h]
    refine ⟨P, hline.symm ▸ hp, hline.symm ▸ hq, ?_⟩
    intro t
    rw [hline]
    apply (kleinCircleForm_zero_iff c R _).mp
    rw [klein_kleinSegment, kleinCircleForm_combo _ _ _ _ _ _ (by ring)]
    rw [(kleinCircleForm_zero_iff c R p).mpr hp,
      (kleinCircleForm_zero_iff c R q).mpr hq]
    ring

end WP.V5.Local.ConformalWitness.ChordGerms
