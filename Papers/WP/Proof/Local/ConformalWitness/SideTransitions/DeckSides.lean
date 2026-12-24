import Papers.WP.Proof.Local.ConformalWitness.ThinTubes.ActualRectangle
import Papers.WP.Proof.Local.ConformalWitness.RootSectors.ActualRoot
import Papers.WP.Proof.Geometry.ClosedDiskKleinOrientation

/-! The ACTUAL deck side transition: ambient orientation is preserved, and
terminal edge-endpoint reversal exchanges its two original transverse sides. -/

noncomputable section
open Set Topology Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.SideTransitions

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ChordGerms
open WP.V5.Local.ConformalWitness.ThinTubes
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

/-- Actual PSL triple orientation, derived using a genuine SL representative.
No free SL preimage, finite area, or ambient-orientation field is assumed. -/
theorem psl_orient_negative_iff (a : PSL2) (p q z : ℍ) :
    orient (klein (a • p)) (klein (a • q)) (klein (a • z)) < 0 ↔
      orient (klein p) (klein q) (klein z) < 0 := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
  have h := slKlein_orient_negative_iff A (klein p) (klein q) (klein z)
    (klein_norm_lt_one p).le (klein_norm_lt_one q).le (klein_norm_lt_one z).le
  rw [kleinAction_klein, kleinAction_klein, kleinAction_klein] at h
  exact h

/-- The two SAME ordered original endpoint tests exchange signs under the
actual a^-1 transition, rather than a guessed affine parameter reversal. -/
theorem inverse_endpoint_side_iff (a : PSL2) (z : ℍ) :
    (complexCross (radialVector a) (klein z) < 0 ↔
      0 < complexCross (radialVector a⁻¹) (klein (a⁻¹ • z))) ∧
    (0 < complexCross (radialVector a) (klein z) ↔
      complexCross (radialVector a⁻¹) (klein (a⁻¹ • z)) < 0) := by
  have hin (w : ℍ) : orient (radialVector a⁻¹) 0 (klein w) =
      -complexCross (radialVector a⁻¹) (klein w) := by
    simp only [orient, cross, complexCross, Complex.sub_re, Complex.sub_im,
      Complex.zero_re, Complex.zero_im]
    ring
  have hout (w : ℍ) : orient (radialVector a) 0 (klein w) =
      -complexCross (radialVector a) (klein w) := by
    simp only [orient, cross, complexCross, Complex.sub_re, Complex.sub_im,
      Complex.zero_re, Complex.zero_im]
    ring
  have h0 (v w : ℂ) : orient 0 v w = complexCross v w := by
    simp only [orient, sub_zero, cross, complexCross]
  have hn := psl_orient_negative_iff a⁻¹ UpperHalfPlane.I (a • UpperHalfPlane.I) z
  have hp := psl_orient_negative_iff a⁻¹ (a • UpperHalfPlane.I) UpperHalfPlane.I z
  rw [inv_smul_smul, klein_root] at hn hp
  change orient (radialVector a⁻¹) 0 (klein (a⁻¹ • z)) < 0 ↔
    orient 0 (radialVector a) (klein z) < 0 at hn
  change orient 0 (radialVector a⁻¹) (klein (a⁻¹ • z)) < 0 ↔
    orient (radialVector a) 0 (klein z) < 0 at hp
  rw [hin, h0] at hn
  rw [h0, hout] at hp
  exact ⟨by simpa only [neg_lt_zero] using hn.symm,
    by simpa only [neg_lt_zero] using hp.symm⟩

/-- The exact actual projected point is preserved simultaneously with both
terminal-side iff's. This is not just an abstract side involution. -/
theorem actual_deck_sides (Gamma : SurfaceGroup) (a : PSL2) (ha : a ∈ Gamma.val.group)
    (z : ℍ) :
    projection Gamma (a⁻¹ • z) = projection Gamma z ∧
      (complexCross (radialVector a) (klein z) < 0 ↔
        0 < complexCross (radialVector a⁻¹) (klein (a⁻¹ • z))) ∧
      (0 < complexCross (radialVector a) (klein z) ↔
        complexCross (radialVector a⁻¹) (klein (a⁻¹ • z)) < 0) :=
  ⟨projection_smul Gamma ⟨a⁻¹, Gamma.val.group.inv_mem ha⟩ z, inverse_endpoint_side_iff a z⟩

/-- Every point of the SAME actual rectangle retains its quotient point and
has the genuinely reversed incoming cross sign, calibrated by its original y. -/
theorem rectangle_terminal_sides (Gamma : SurfaceGroup) (a : PSL2)
    (ha : a ∈ Gamma.val.group) (hv : radialVector a ≠ 0) (s t eps : ℝ)
    (hB : ∀ p ∈ rectangle s t eps,
      planeCoordinates (radialVector a) hv p ∈ ball (0 : ℂ) 1)
    (p : rectangle s t eps) :
    let L := liftRectangle (radialVector a) hv s t eps hB
    projection Gamma (a⁻¹ • L p) = projection Gamma (L p) ∧
      (complexCross (radialVector a⁻¹) (klein (a⁻¹ • L p)) < 0 ↔ 0 < p.val.2) ∧
      (0 < complexCross (radialVector a⁻¹) (klein (a⁻¹ • L p)) ↔ p.val.2 < 0) := by
  let L := liftRectangle (radialVector a) hv s t eps hB
  obtain ⟨hpoint, hn, hp⟩ := actual_deck_sides Gamma a ha (L p)
  have hc := planeCoordinates_side (radialVector a) hv p.val.1 p.val.2
  have hLK := liftRectangle_klein (radialVector a) hv s t eps hB p
  change klein (L p) = planeCoordinates (radialVector a) hv p.val at hLK
  rw [← hLK] at hc
  exact ⟨hpoint, hp.symm.trans hc.1, hn.symm.trans hc.2⟩

end WP.V5.Local.ConformalWitness.SideTransitions
