import Papers.WP.Proof.Geometry.OrientedBoundaryReflectionLift
import Papers.WP.Proof.Geometry.HyperbolicAxisOrientation
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiRoundedArc

/-! Reversing the actual hyperbolic deck axis exchanges its two original
Fermi sides and identifies the corresponding physical parallels. -/

noncomputable section
set_option autoImplicit false
open Function Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness WP.Geometry.HyperbolicBoundary WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

private theorem inverse_actual_hyperbolic_frame_is_antidiagonal
    (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|) (hg' : 2 < |Matrix.trace (g⁻¹).val|) :
    let Q := (conjugator g⁻¹ hg')⁻¹ * conjugator g hg
    Q 0 0 = 0 ∧ Q 1 1 = 0 := by
  let P := conjugator g hg
  let P' := conjugator g⁻¹ hg'
  let Q := P'⁻¹ * P
  have hIsom : Isometry (fun t : ℝ => hyperbolicAxis g hg (-t)) := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [(isometry_hyperbolicAxis g hg).dist_eq,dist_neg_neg]
  obtain ⟨s,hs⟩ := axis_eq_shift g⁻¹ hg' (fun t => hyperbolicAxis g hg (-t)) hIsom
    (translationLength g) (translationLength_pos g hg)
    (inverse_axis_translates g _ (translationLength g) (hyperbolicAxis_translates g hg))
  have hAxis (t : ℝ) : Q • axis t = axis (-t+s) := by
    have he : P • axis t = P' • axis (-t+s) := by
      have h := hs (-t)
      simpa only [neg_neg,hyperbolicAxis,conjugateAxis,P,P'] using h
    change (P'⁻¹*P) • axis t = _
    rw [mul_smul,he,inv_smul_smul]
  have hDiam := diameter_of_axis_range Q (fun t => ⟨-t+s,(hAxis t).symm⟩)
  refine (diagonal_or_antidiagonal_of_diameter Q hDiam).resolve_left ?_
  rintro ⟨hb,hc⟩
  have he (t : ℝ) : t + Real.log (Q 0 0 ^ 2) = -t+s :=
    isometry_axis.injective ((smul_axis_of_offDiagonal_zero Q hb hc t).symm.trans (hAxis t))
  linarith only [he 0,he 1]

private theorem actual_antidiagonal_fermi_slope (Q : SL(2, ℝ)) (hQ₀ : Q 0 0 = 0) (hQ₁ : Q 1 1 = 0)
    (x : ℍ) : (Q • x).re / (Q • x).im = -(x.re / x.im) := by
  obtain ⟨hReal,hDen⟩ := antidiagonal_re Q hQ₀ hQ₁ x
  let D := (Q 1 0*x.re)^2+(Q 1 0*x.im)^2
  have hImag : (Q • x).im = x.im / D := by
    change ((Matrix.SpecialLinearGroup.mapGL ℝ Q) • x).im = _
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    norm_num [UpperHalfPlane.denom,hQ₁,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two,D]
  change (Q • x).re / (Q • x).im = _
  rw [hImag,hReal]
  change (-x.re / D) / (x.im / D) = _
  field_simp [hDen.ne',x.im_ne_zero]
  exact congrArg Neg.neg (mul_div_cancel_right₀ x.re hDen.ne')

/-- The selected positive-normal-form Fermi radial coordinate changes
sign exactly for the inverse of the original hyperbolic deck matrix. -/
theorem original_fermi_radius_of_inverse_deck
    (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|) (hg' : 2 < |Matrix.trace (g⁻¹).val|) (x : ℍ) :
    (originalFermiSecantChart (conjugator g⁻¹ hg') x).im = -(originalFermiSecantChart (conjugator g hg) x).im := by
  let P := conjugator g hg
  let P' := conjugator g⁻¹ hg'
  let Q := P'⁻¹ * P
  obtain ⟨hQ₀,hQ₁⟩ := inverse_actual_hyperbolic_frame_is_antidiagonal g hg hg'
  have hX : (P'⁻¹ : SL(2, ℝ)) • x = Q • ((P⁻¹ : SL(2, ℝ)) • x) := by
    rw [show Q = P'⁻¹*P from rfl,mul_smul,smul_inv_smul]
  change (fermiCoordinates (P'⁻¹ • x)).1 = -(fermiCoordinates (P⁻¹ • x)).1
  rw [hX]
  change Real.arsinh ((Q • (P⁻¹ • x)).re / (Q • (P⁻¹ • x)).im) =
    -Real.arsinh ((P⁻¹ • x).re / (P⁻¹ • x).im)
  rw [actual_antidiagonal_fermi_slope Q hQ₀ hQ₁,Real.arsinh_neg]

/-- Opposite deck orientations describe the same exact physical
parallel at their opposite signed radial levels. -/
theorem original_fermi_parallel_range_of_inverse_deck
    (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|) (hg' : 2 < |Matrix.trace (g⁻¹).val|) (r : ℝ) :
    range (fun s : ℝ => conjugator g⁻¹ hg' • fermiPoint (-r) s) =
      range (fun s : ℝ => conjugator g hg • fermiPoint r s) := by
  let P := conjugator g hg
  let P' := conjugator g⁻¹ hg'
  let d := originalFermiSecantChart P
  let d' := originalFermiSecantChart P'
  ext x
  have hRad : (d' x).im = -(d x).im := original_fermi_radius_of_inverse_deck g hg hg' x
  have hPoint (Q : SL(2, ℝ)) (l : ℝ) :
      x ∈ range (fun s : ℝ => Q • fermiPoint l s) ↔ (originalFermiSecantChart Q x).im = l := by
    constructor
    · rintro ⟨s,rfl⟩
      rw [originalFermiSecantChart_point]
    · intro he
      use (originalFermiSecantChart Q x).re
      apply (originalFermiSecantChart Q).injective
      rw [originalFermiSecantChart_point]
      exact Complex.ext rfl he.symm
  rw [hPoint,hPoint]
  change (d' x).im = -r ↔ (d x).im = r
  rw [hRad,neg_inj]

end WP.Spectral.RelativeGeodesic
