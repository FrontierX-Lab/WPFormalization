import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.OriginalHullIdealSet
import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.IdealChordOrientation
import Papers.WP.Proof.Geometry.IdealEndpointNormalizer

/-! Strict alternating ideal endpoints contradict disjointness of the
original sign domains, in arbitrary translated ambient lifts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel Axial.Classification
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.EuclideanConvexFan WP.Topology.LineDiskCompactification WP.Geometry.HyperbolicBoundary
open WP.V5.Local.CoreCover WP.V5.Local.ConformalWitness.AnchoredHull

private abbrev slGL : SL(2, ℝ) →* GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ

/-- Individual accessible ideal endpoints expressed in the common Klein disk. -/
def originalAccessibleIdealPoints (K : Subgroup SL(2, ℝ)) (D : Set (OrbitSurface K))
    (x : ℍ) (P : SL(2, ℝ)) : Set ℂ :=
  (fun z : ℂ => Complex.I * z) '' originalComponentAxialIdealEndpoints K D x P

private theorem originalAccessibleIdealPoints_norm_one
    (K : Subgroup SL(2, ℝ)) (D : Set (OrbitSurface K)) (x : ℍ) (P : SL(2, ℝ))
    {z : ℂ} (hz : z ∈ originalAccessibleIdealPoints K D x P) : ‖z‖ = 1 := by
  obtain ⟨w,⟨a,ha, h | h⟩,rfl⟩ := hz
  · rw [h, norm_mul, Complex.norm_I, one_mul]
    exact axisCurve_norm_eq_one_of_endpoint _ _ (Or.inl rfl)
  · rw [h, norm_mul, Complex.norm_I, one_mul]
    exact axisCurve_norm_eq_one_of_endpoint _ _ (Or.inr rfl)

private theorem originalAccessibleIdealPoints_frame
    (K : Subgroup SL(2, ℝ)) (D : Set (OrbitSurface K)) (x : ℍ) (M P : SL(2, ℝ))
    {z : ℂ} (hz : z ∈ originalAccessibleIdealPoints K D x P) :
    kleinAction (slGL M) z ∈ originalAccessibleIdealPoints K D x (M * P) := by
  obtain ⟨w,⟨a,ha, h | h⟩,rfl⟩ := hz
  · refine ⟨axisCurve ((M * P) * conjugator a ha) 0, ⟨a,ha,Or.inl rfl⟩, ?_⟩
    change Complex.I * axisCurve ((M * P) * conjugator a ha) 0 = kleinAction (slGL M) (Complex.I * w)
    rw [h, I_mul_axisCurve_zero_eq_klein_ideal, I_mul_axisCurve_zero_eq_klein_ideal,
      mul_assoc, slKleinAction_mul_closed _ _ (by simp)]
  · refine ⟨axisCurve ((M * P) * conjugator a ha) 1, ⟨a,ha,Or.inr rfl⟩, ?_⟩
    change Complex.I * axisCurve ((M * P) * conjugator a ha) 1 = kleinAction (slGL M) (Complex.I * w)
    rw [h, I_mul_axisCurve_one_eq_klein_ideal, I_mul_axisCurve_one_eq_klein_ideal,
      mul_assoc, slKleinAction_mul_closed _ _ (by simp)]

private theorem originalAccessibleIdealPoints_left_endpoint
    (K : Subgroup SL(2, ℝ)) (D : Set (OrbitSurface K)) (x : ℍ) (P : SL(2, ℝ))
    (h : -Complex.I ∈ originalAccessibleIdealPoints K D x P) :
    (-1 : ℂ) ∈ originalComponentAxialIdealEndpoints K D x P := by
  obtain ⟨w, hw, he⟩ := h
  have hEq : w = -1 := mul_left_cancel₀ Complex.I_ne_zero (by simpa using he)
  exact hEq ▸ hw

private theorem originalAccessibleIdealPoints_right_endpoint
    (K : Subgroup SL(2, ℝ)) (D : Set (OrbitSurface K)) (x : ℍ) (P : SL(2, ℝ))
    (h : Complex.I ∈ originalAccessibleIdealPoints K D x P) :
    (1 : ℂ) ∈ originalComponentAxialIdealEndpoints K D x P := by
  obtain ⟨w, hw, he⟩ := h
  have hEq : w = 1 := mul_left_cancel₀ Complex.I_ne_zero (by simpa using he)
  exact hEq ▸ hw

private theorem orient_vertical (z : ℂ) : orient (-Complex.I) Complex.I z = -2 * z.re := by
  simp only [orient, cross, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, sub_zero, zero_mul, zero_sub]
  ring

/-- Disjoint original domains give no strict alternation between their
actual accessible Klein endpoints, including an arbitrary deck translate. -/
theorem original_domains_no_accessible_ideal_alternation (K : Subgroup SL(2, ℝ))
    {U V : Set (OrbitSurface K)} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (x y : ℍ) (hx : OrbitSurface.projection K x ∈ U) (hy : OrbitSurface.projection K y ∈ V)
    (P₀ : SL(2, ℝ)) (g : K) {a b u v : ℂ}
    (ha : a ∈ originalAccessibleIdealPoints K U x P₀) (hb : b ∈ originalAccessibleIdealPoints K U x P₀)
    (hu : u ∈ originalAccessibleIdealPoints K V y (P₀ * g.val)) (hv : v ∈ originalAccessibleIdealPoints K V y (P₀ * g.val)) :
    ¬ orient a b u * orient a b v < 0 := by
  intro h
  have haN := originalAccessibleIdealPoints_norm_one K U x P₀ ha
  have hbN := originalAccessibleIdealPoints_norm_one K U x P₀ hb
  have huN := originalAccessibleIdealPoints_norm_one K V y (P₀ * g.val) hu
  have hvN := originalAccessibleIdealPoints_norm_one K V y (P₀ * g.val) hv
  have hab : a ≠ b := by
    intro he
    simp [he, orient, cross] at h
  let P := arbitraryIdealFrame a b haN hbN hab
  let M := P⁻¹
  have hFrame := arbitraryIdealFrame_endpoints a b haN hbN hab
  have hInverse := slKlein_inverse_ideal_images P
  rw [hFrame.1,hFrame.2] at hInverse
  have hA : -Complex.I ∈ originalAccessibleIdealPoints K U x (M * P₀) := by
    simpa only [M, hInverse.1] using originalAccessibleIdealPoints_frame K U x M P₀ ha
  have hB : Complex.I ∈ originalAccessibleIdealPoints K U x (M * P₀) := by
    simpa only [M, hInverse.2] using originalAccessibleIdealPoints_frame K U x M P₀ hb
  obtain ⟨u', hu', huEq⟩ := originalAccessibleIdealPoints_frame K V y M (P₀ * g.val) hu
  obtain ⟨v', hv', hvEq⟩ := originalAccessibleIdealPoints_frame K V y M (P₀ * g.val) hv
  change Complex.I * u' = kleinAction (slGL M) u at huEq
  change Complex.I * v' = kleinAction (slGL M) v at hvEq
  have hNorm (z : ℂ) (hz : ‖z‖ = 1) :=
    kleinAction_orient_sign_closed (slGL M) a b z haN.le hbN.le hz.le
  have hTran (z : ℂ) (hz : ‖z‖ = 1) :
      (0 < orient (-Complex.I) Complex.I (kleinAction (slGL M) z) ↔ 0 < orient a b z) ∧
      (orient (-Complex.I) Complex.I (kleinAction (slGL M) z) < 0 ↔ orient a b z < 0) := by
    simpa only [M, hInverse.1, hInverse.2, (show (slGL P⁻¹).val.det = 1 by simp),
      one_pow, one_mul] using hNorm z hz
  have hS : orient (-Complex.I) Complex.I (Complex.I * u') *
      orient (-Complex.I) Complex.I (Complex.I * v') < 0 := by
    rw [huEq,hvEq]
    rcases mul_neg_iff.mp h with h | h
    · exact mul_neg_of_pos_of_neg ((hTran u huN).1.mpr h.1) ((hTran v hvN).2.mpr h.2)
    · exact mul_neg_of_neg_of_pos ((hTran u huN).2.mpr h.1) ((hTran v hvN).1.mpr h.2)
  rw [orient_vertical, orient_vertical] at hS
  have hCross : u'.im * v'.im < 0 := by
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at hS
    nlinarith only [hS]
  exact (original_disjoint_components_no_alternating_translated_axial_ideal_endpoints K hU hV hUV
    x y hx hy (M * P₀) g (originalAccessibleIdealPoints_left_endpoint K U x (M * P₀) hA)
    (originalAccessibleIdealPoints_right_endpoint K U x (M * P₀) hB)
    (by simpa only [mul_assoc] using hu') (by simpa only [mul_assoc] using hv')) hCross

end WP.V5.Spectral.Classical
