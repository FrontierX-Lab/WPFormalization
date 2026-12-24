import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalCyclicGreenCoordinates
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PinchingSeparatedGreenRows
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingSignedCyclicChart

/-! The two fixed-area row formulas read the actual periodized kernel of
the original complete elementary models. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis

private theorem negative_integer_period (F : ℝ → ℂ) (θ : ℝ) :
    (∑' n : ℤ, F (θ-(n : ℝ))) = ∑' n : ℤ, F ((n : ℝ)+θ) := by
  rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ => F ((n : ℝ)+θ))]
  apply tsum_congr
  intro n
  change F (θ-(n : ℝ)) = F (((-n : ℤ) : ℝ)+θ)
  rw [Int.cast_neg,sub_eq_add_neg,add_comm]

private theorem positive_pinching_fermi_sum_eq_row (z : ℂ) (ell a b t v : ℝ)
    (he : 0 < ell) (ha : 0 < a) (hb : b ≠ 0) :
    (∑' n : ℤ, freeHyperbolicResolventKernel z
      (2 * (Real.cosh (Real.arsinh (a/ell)) * Real.cosh (Real.arsinh (b/ell)) *
        Real.cosh (ell*t - ell*(v+n)) - Real.sinh (Real.arsinh (a/ell)) *
        Real.sinh (Real.arsinh (b/ell)) - 1))) =
      pinchingSeparatedGreenRow z ell a b (t-v) := by
  rcases lt_or_gt_of_ne hb with h | h
  · simp only [pinchingSeparatedGreenRow,ite_eq_right h.not_gt,
      ite_eq_left (show b < 0 ∧ 0 < ell from ⟨h,he⟩)]
    rw [← negative_integer_period (fun w => freeHyperbolicResolventKernel z
      (acrossWaistAreaDisplacement ell a (-b) w)) (t-v)]
    apply tsum_congr
    intro n
    have hD := across_waist_area_displacement_at_fermi ell a (-b) t (v+(n : ℝ)) he
    rw [fermi_cosh_distance_of_coordinates, Real.cosh_neg, Real.sinh_neg] at hD
    rw [show (-b)/ell = -(b/ell) by ring,Real.arsinh_neg,Real.cosh_neg,Real.sinh_neg] at hD
    rw [show t-v-(n : ℝ)=t-(v+(n : ℝ)) by ring,← hD]
    congr 1
    ring
  · simp only [pinchingSeparatedGreenRow,ite_eq_left h]
    rw [← negative_integer_period (fun w => freeHyperbolicResolventKernel z
      (sameSideCylinderDisplacement ell a b w)) (t-v)]
    apply tsum_congr
    intro n
    have hD := sameSideCylinderDisplacement_positive ell a b t (v+(n : ℝ)) he ha h
    rw [fermi_cosh_distance_of_coordinates] at hD
    rw [show t-v-(n : ℝ)=t-(v+(n : ℝ)) by ring,← hD]

/-- The same exact quotient row in the continuously framed literal
marking, with the entire signed model on the original positive waist. -/
theorem actual_literal_positive_pinching_green_row (ell : ℝ) (he : 0 < ell)
    (z : ℂ) (a b t v : ℝ) (ha : 0 < a) (hb : b ≠ 0) :
    let g := literalPinchingMarkedWord ell
    let q := OrbitSurface.projection (Subgroup.zpowers g)
    orbitHyperbolicGreenKernel (Subgroup.zpowers g) z
      (q (literalPinchingWorldPoint ell a t he.le ha)) (q (literalPositivePinchingPoint ell he b v)) =
      pinchingSeparatedGreenRow z ell a b (t-v) := by
  dsimp only
  let g := literalPinchingMarkedWord ell
  let A := literalPositivePinchingFermiFrame ell he
  let P := literalPositivePinchingPoint ell he
  have hg : Function.Injective (fun n : ℤ => (g⁻¹)^n) := by
    intro i j hij
    have h := congrArg (fun m : SL(2, ℝ) => m • P b v) hij
    rw [literal_positive_pinching_deck_zpow,literal_positive_pinching_deck_zpow] at h
    have h' := injective_literal_positive_pinching_point_angle ell he b h
    exact_mod_cast add_left_cancel h'
  rw [← literal_positive_pinching_point_eq_stable ell he a t ha]
  rw [← Subgroup.zpowers_inv (g := g),original_cyclic_green_projection_zpow _ hg]
  refine Eq.trans (tsum_congr (fun n => ?_)) (positive_pinching_fermi_sum_eq_row z ell a b t v he ha hb)
  rw [literal_positive_pinching_deck_zpow]
  change freeHyperbolicGreenProfile z
    (dist (A • fermiPoint (Real.arsinh (a/ell)) (ell*t))
      (A • fermiPoint (Real.arsinh (b/ell)) (ell*(v+n)))) = _
  rw [(isometry_smul ℍ A).dist_eq]
  unfold freeHyperbolicGreenProfile
  change freeHyperbolicResolventKernel z
    (2 * (Real.cosh (dist (fermiPoint (Real.arsinh (a/ell)) (ell*t))
      (fermiPoint (Real.arsinh (b/ell)) (ell*(v+n)))) - 1)) = _
  rw [fermi_cosh_distance_of_coordinates]

/-- The actual complete unit-width parabolic model reads the retained
zero-waist row, for either orientation of its primitive generator. -/
theorem actual_zero_pinching_green_row (g P : SL(2, ℝ)) (d : ℝ)
    (hd : d = 1 ∨ d = -1)
    (hForm : inFrame P g = unipotent d ∨ inFrame P g = -unipotent d)
    (z : ℂ) (a b t v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let q := OrbitSurface.projection (Subgroup.zpowers g)
    orbitHyperbolicGreenKernel (Subgroup.zpowers g) z
      (q (P • originalCuspAreaPoint a t ha)) (q (P • originalCuspAreaPoint b v hb)) =
      pinchingSeparatedGreenRow z 0 a b (t-v) := by
  dsimp only
  have hd₀ : d ≠ 0 := hd.elim (fun h => h.symm ▸ one_ne_zero)
    (fun h => h.symm ▸ neg_ne_zero.mpr one_ne_zero)
  rw [original_parabolic_cyclic_green_area g P d hd₀ hForm]
  simp only [pinchingSeparatedGreenRow,ite_eq_left hb]
  rcases hd with h | h
  · rw [← negative_integer_period (fun w => freeHyperbolicResolventKernel z
      (sameSideCylinderDisplacement 0 a b w)) (t-v)]
    apply tsum_congr
    intro n
    rw [sameSideCylinderDisplacement_zero_formula a b _ ha hb,h,mul_one]
    congr 1
    ring
  · apply tsum_congr
    intro n
    rw [sameSideCylinderDisplacement_zero_formula a b _ ha hb,h]
    congr 1
    ring

/-- At zero the same original marked group and frame read the actual
width-one parabolic cyclic Green kernel. -/
theorem actual_literal_zero_pinching_green_row (z : ℂ) (a b t v : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    let g := literalPinchingMarkedWord 0
    let q := OrbitSurface.projection (Subgroup.zpowers g)
    orbitHyperbolicGreenKernel (Subgroup.zpowers g) z
      (q (literalPinchingWorldPoint 0 a t le_rfl ha)) (q (literalPinchingWorldPoint 0 b v le_rfl hb)) =
      pinchingSeparatedGreenRow z 0 a b (t-v) := by
  dsimp only
  let g := literalPinchingMarkedWord 0
  let P := literalPinchingEndpointFrame
  have hDeck : pinchingUpperTriangularDeck (Real.exp (0/2)) (Real.exp_ne_zero _) = unipotent 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pinchingUpperTriangularDeck,unipotent]
  have h := literal_pinching_world_frame_conjugacy 0
  rw [literal_pinching_world_frame_zero,hDeck] at h
  have hForm : inFrame P g⁻¹ = -unipotent 1 := by
    have h' : inFrame P (-g⁻¹) = unipotent 1 := by
      unfold inFrame
      rw [mul_assoc,h,← mul_assoc,inv_mul_cancel,one_mul]
    rw [inFrame_neg] at h'
    exact neg_eq_iff_eq_neg.mp h'
  rw [literal_pinching_world_point_zero _ _ ha,literal_pinching_world_point_zero _ _ hb]
  rw [← Subgroup.zpowers_inv (g := g)]
  exact actual_zero_pinching_green_row g⁻¹ P 1 (Or.inl rfl) (Or.inr hForm) z a b t v ha hb

end WP.V5.Spectral.SchulzeExact
