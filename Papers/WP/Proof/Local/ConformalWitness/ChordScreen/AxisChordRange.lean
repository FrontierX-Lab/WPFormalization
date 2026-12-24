import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.ActualRootedPair
import Papers.WP.Proof.Local.ConformalWitness.ChordGerms.ChordTransport

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ChordScreen

open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.V5.Local.ConformalWitness.ChordGerms

/-- A specified true positive-period original axis realizes the WHOLE Klein
chord interval with its ORIGINAL endpoints. This is an equality of point
images; no assertion equates the Klein parameter with arclength. -/
theorem positive_axis_chord_range (a : PSL2) (c : ℝ → ℍ) (hc : Isometry c)
    (P : ℝ) (hp : 0 < P) (ht : ∀ r : ℝ, a • c r = c (r + P))
    (x y : ℝ) (hxy : x ≠ y) :
    c '' uIcc x y = range (kleinSegment (c x) (c y)) := by
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective a
  have hact (z : ℍ) : A • z = a • z := by rw [← hA]; rfl
  have htrans (r : ℝ) : A • c r = c (r + P) := (hact _).trans (ht r)
  have hhyper := hyperbolic_of_positive_axis A c hc P hp htrans
  obtain ⟨s, hs⟩ := axis_eq_shift A hhyper c hc P hp htrans
  let Q := conjugator A hhyper
  have he (r : ℝ) : c r = conjugateAxis Q (r + s) := hs r
  have H := framed_chord_range Q (x + s) (y + s) (by intro h; exact hxy (add_right_cancel h))
  rw [← he x, ← he y] at H
  rw [← H]
  apply subset_antisymm
  · rintro z ⟨r, hr, rfl⟩
    refine ⟨r + s, mem_uIcc.mpr ?_, (he r).symm⟩
    rcases mem_uIcc.mp hr with hr | hr
    · exact Or.inl ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · exact Or.inr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · rintro z ⟨r, hr, rfl⟩
    refine ⟨r - s, ?_, ?_⟩
    · apply mem_uIcc.mpr
      rcases mem_uIcc.mp hr with hr | hr
      · exact Or.inl ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · exact Or.inr ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · rw [he, sub_add_cancel]

/-- The actual period interval has exactly the original based chord image. -/
theorem positive_axis_based_chord (a : PSL2) (c : ℝ → ℍ) (hc : Isometry c)
    (P : ℝ) (hp : 0 < P) (h0 : c 0 = UpperHalfPlane.I)
    (ht : ∀ r : ℝ, a • c r = c (r + P)) :
    c '' Icc 0 P = range (BasedLoops.segment a) := by
  have hP : c P = a • UpperHalfPlane.I := by
    simpa only [zero_add, h0] using (ht 0).symm
  have hr := positive_axis_chord_range a c hc P hp ht 0 P hp.ne
  rw [uIcc_of_le hp.le, h0, hP] at hr
  exact hr

end WP.V5.Local.ConformalWitness.ChordScreen
