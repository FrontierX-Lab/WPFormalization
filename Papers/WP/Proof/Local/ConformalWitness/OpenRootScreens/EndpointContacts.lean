import Papers.WP.Proof.Local.ConformalWitness.OpenRootScreens.MovingContacts

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.OpenRootScreens

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.ConformalWitness.BasedLoops
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

/-- Bilinearity of the actual determinant, with no orientation label. -/
theorem complexCross_smul_smul (r s : ℝ) (v w : ℂ) :
    complexCross (r • v) (s • w) = r * s * complexCross v w := by
  simp only [complexCross, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

theorem complexCross_neg_left (v w : ℂ) : complexCross (-v) w = -complexCross v w := by
  simp only [complexCross, Complex.neg_re, Complex.neg_im]
  ring

theorem complexCross_neg_right (v w : ℂ) : complexCross v (-w) = -complexCross v w := by
  simp only [complexCross, Complex.neg_re, Complex.neg_im]
  ring

/-- Literal moving original endpoints in the actual Klein chart. -/
def movingDet (a b : PSL2) (x : ℍ) : ℝ :=
  complexCross (klein (a • x) - klein x) (klein (b • x) - klein x)

theorem continuous_movingDet (a b : PSL2) : Continuous (movingDet a b) :=
  continuous_complexCross.comp
    (((continuous_klein.comp (isometry_smul ℍ a).continuous).sub continuous_klein).prodMk
      ((continuous_klein.comp (isometry_smul ℍ b).continuous).sub continuous_klein))

/-- All FOUR actual incident endpoint tests, at the SAME root point. -/
def signedCorners (a b : PSL2) (x : ℍ) : Prop :=
  movingDet a b x ≠ 0 ∧ movingDet a b⁻¹ x ≠ 0 ∧
    movingDet a⁻¹ b x ≠ 0 ∧ movingDet a⁻¹ b⁻¹ x ≠ 0

theorem isOpen_signedCorners (a b : PSL2) : IsOpen {x | signedCorners a b x} :=
  ((isClosed_eq (continuous_movingDet a b) continuous_const).isOpen_compl).inter
    (((isClosed_eq (continuous_movingDet a b⁻¹) continuous_const).isOpen_compl).inter
      (((isClosed_eq (continuous_movingDet a⁻¹ b) continuous_const).isOpen_compl).inter
        ((isClosed_eq (continuous_movingDet a⁻¹ b⁻¹) continuous_const).isOpen_compl)))

/-- The original actual crossing witness supplies EVERY signed corner
nondegeneracy at I; neither a coherent sign nor rank is used in its place. -/
theorem signedCorners_at_I (a b : PSL2) (hr : alternatingRays ![a, b])
    (hopA : radialDirection a⁻¹ = -radialDirection a)
    (hopB : radialDirection b⁻¹ = -radialDirection b) : signedCorners a b UpperHalfPlane.I := by
  have hd : complexCross (radialDirection a) (radialDirection b) ≠ 0 := by
    intro hz
    have hprod : complexCross (radialDirection a⁻¹ - radialDirection a)
        (radialDirection b - radialDirection a) *
      complexCross (radialDirection a⁻¹ - radialDirection a)
        (radialDirection b⁻¹ - radialDirection a) < 0 := hr.2.2.2.2
    have he : complexCross (-radialDirection a - radialDirection a)
        (radialDirection b - radialDirection a) =
        -2 * complexCross (radialDirection a) (radialDirection b) := by
      simp only [complexCross, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im]
      ring
    have hfirst : complexCross (radialDirection a⁻¹ - radialDirection a)
        (radialDirection b - radialDirection a) = 0 := by rw [hopA, he, hz, mul_zero]
    rw [hfirst, zero_mul] at hprod
    exact (lt_irrefl 0) hprod
  have hkI : klein UpperHalfPlane.I = 0 := by
    apply Complex.ext <;> norm_num [klein, kleinDenom]
  have hraw (u v : PSL2) (h : complexCross (radialDirection u) (radialDirection v) ≠ 0) :
      movingDet u v UpperHalfPlane.I ≠ 0 := by
    intro hz
    apply h
    have hz' : complexCross (radialVector u) (radialVector v) = 0 := by
      simpa only [movingDet, hkI, sub_zero, radialVector] using hz
    rw [radialDirection, radialDirection, complexCross_smul_smul, hz', mul_zero]
  refine ⟨hraw a b hd, hraw a b⁻¹ ?_, hraw a⁻¹ b ?_, hraw a⁻¹ b⁻¹ ?_⟩
  · rw [hopB, complexCross_neg_right]
    exact neg_ne_zero.mpr hd
  · rw [hopA, complexCross_neg_left]
    exact neg_ne_zero.mpr hd
  · rw [hopA, hopB, complexCross_neg_left, complexCross_neg_right, neg_neg]
    exact hd

/-- Two actual Klein chord images with common start and nonzero determinant
meet ONLY at that original start. This is a direct whole-point statement. -/
theorem chord_images_meet_at_start (p q r : ℍ)
    (hd : complexCross (klein q - klein p) (klein r - klein p) ≠ 0)
    {z : ℍ} (hq : z ∈ range (kleinSegment p q)) (hr : z ∈ range (kleinSegment p r)) : z = p := by
  obtain ⟨s, hs⟩ := hq
  obtain ⟨t, ht⟩ := hr
  have he := congrArg klein (hs.trans ht.symm)
  rw [klein_kleinSegment, klein_kleinSegment] at he
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
  have hdet : (s : ℝ) * complexCross (klein q - klein p) (klein r - klein p) = 0 := by
    simp only [complexCross, Complex.sub_re, Complex.sub_im]
    linear_combination ((klein r).im - (klein p).im) * hre -
      ((klein r).re - (klein p).re) * him
  have hs0 : s = 0 := Subtype.ext ((mul_eq_zero.mp hdet).resolve_right hd)
  exact hs.symm.trans ((congrArg (kleinSegment p q) hs0).trans (kleinSegment_zero p q))

/-- Every one of the FOUR actual endpoint contact words has only the
original endpoint parameters, on the SAME moving-root chords. -/
theorem cross_endpoint_contact_fibers (a b g : PSL2) (x : ℍ)
    (hc : signedCorners a b x) (s t : unitInterval)
    (hw : g = 1 ∨ g = b ∨ g = a⁻¹ ∨ g = b * a⁻¹)
    (he : g • movingChord a x s = movingChord b x t) :
    (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  have hax : x ≠ a • x := by
    intro h
    apply hc.1
    simp only [movingDet, ← h, sub_self, complexCross, Complex.zero_re, Complex.zero_im,
      zero_mul]
  have hbx : x ≠ b • x := by
    intro h
    apply hc.1
    simp only [movingDet, ← h, sub_self, complexCross, Complex.zero_re, Complex.zero_im,
      mul_zero]
  have ha0 (r : unitInterval) (hr : movingChord a x r = x) : r = 0 :=
    ChordGerms.chord_injective hax (hr.trans (movingChord_zero a x).symm)
  have ha1 (r : unitInterval) (hr : movingChord a x r = a • x) : r = 1 :=
    ChordGerms.chord_injective hax (hr.trans (movingChord_one a x).symm)
  have hb0 (r : unitInterval) (hr : movingChord b x r = x) : r = 0 :=
    ChordGerms.chord_injective hbx (hr.trans (movingChord_zero b x).symm)
  have hb1 (r : unitInterval) (hr : movingChord b x r = b • x) : r = 1 :=
    ChordGerms.chord_injective hbx (hr.trans (movingChord_one b x).symm)
  have hInvA : a⁻¹ • movingChord a x s ∈ range (movingChord a⁻¹ x) :=
    (moving_inverse_tail_range a x).subset ⟨_, mem_range_self s, rfl⟩
  have hInvB : b⁻¹ • movingChord b x t ∈ range (movingChord b⁻¹ x) :=
    (moving_inverse_tail_range b x).subset ⟨_, mem_range_self t, rfl⟩
  rcases hw with hw | hw | hw | hw
  · rw [hw, one_smul] at he
    have hz : movingChord a x s = x := chord_images_meet_at_start x (a • x) (b • x)
      hc.1 (mem_range_self s) ⟨t, he.symm⟩
    exact ⟨Or.inl (ha0 s hz), Or.inl (hb0 t (he.symm.trans hz))⟩
  · rw [hw] at he
    have he' : movingChord a x s = b⁻¹ • movingChord b x t := by
      have h := congrArg (fun z : ℍ => b⁻¹ • z) he
      simpa only [inv_smul_smul] using h
    have hm : movingChord a x s ∈ range (movingChord b⁻¹ x) := by
      rw [he']
      exact hInvB
    have hz : movingChord a x s = x :=
      chord_images_meet_at_start x (a • x) (b⁻¹ • x) hc.2.1 (mem_range_self s) hm
    have hzB : movingChord b x t = b • x :=
      he.symm.trans (congrArg (fun z : ℍ => b • z) hz)
    exact ⟨Or.inl (ha0 s hz), Or.inr (hb1 t hzB)⟩
  · rw [hw] at he
    have hz : a⁻¹ • movingChord a x s = x :=
      chord_images_meet_at_start x (a⁻¹ • x) (b • x) hc.2.2.1 hInvA ⟨t, he.symm⟩
    have hzA : movingChord a x s = a • x := by
      have h := congrArg (fun z : ℍ => a • z) hz
      simpa only [smul_inv_smul] using h
    exact ⟨Or.inr (ha1 s hzA), Or.inl (hb0 t (he.symm.trans hz))⟩
  · rw [hw] at he
    have he' : a⁻¹ • movingChord a x s = b⁻¹ • movingChord b x t := by
      have h := congrArg (fun z : ℍ => b⁻¹ • z) he
      simpa only [mul_smul, inv_smul_smul] using h
    have hm : a⁻¹ • movingChord a x s ∈ range (movingChord b⁻¹ x) := by
      rw [he']
      exact hInvB
    have hz : a⁻¹ • movingChord a x s = x :=
      chord_images_meet_at_start x (a⁻¹ • x) (b⁻¹ • x) hc.2.2.2 hInvA hm
    have hzA : movingChord a x s = a • x := by
      have h := congrArg (fun z : ℍ => a • z) hz
      simpa only [smul_inv_smul] using h
    have hzB : movingChord b x t = b • x := by
      have h := congrArg (fun z : ℍ => b • z) (he'.symm.trans hz)
      simpa only [smul_inv_smul] using h
    exact ⟨Or.inr (ha1 s hzA), Or.inr (hb1 t hzB)⟩

end WP.V5.Local.ConformalWitness.OpenRootScreens
