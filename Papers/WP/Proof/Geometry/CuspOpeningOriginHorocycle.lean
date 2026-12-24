import Papers.WP.Proof.Geometry.CuspOpeningAxis

/-! At the unchanged ideal origin, the new rib pairing preserves the
literal old horocycle parameter, for either coherent SL representative. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening

/-- The Euclidean diameter of the unique horocycle through a point and
tangent to the unchanged ideal origin is transported exactly from zero
to one by (O.3). In particular the horizontal cusp decoration is the
same for the old translation and for any positive opened length. -/
theorem opening_origin_horocycle_parameter (d : ℝ) (z : ℍ) :
    Complex.normSq (((openingMatrix d • z : ℍ) : ℂ) - 1) / (openingMatrix d • z).im =
      Complex.normSq (z : ℂ) / z.im := by
  let M := openingMatrix d
  let g := Matrix.SpecialLinearGroup.mapGL ℝ M
  let δ : ℂ := UpperHalfPlane.denom g z
  have hδ : δ ≠ 0 := UpperHalfPlane.denom_ne_zero g z
  have hδForm : δ = (d:ℂ)*(z:ℂ)+1 := by
    change ((M 1 0 : ℝ):ℂ)*(z:ℂ)+((M 1 1 : ℝ):ℂ) = _
    simp [M,openingMatrix]
  have hIm : (M • z).im = z.im / Complex.normSq δ := by
    change (g • z).im = _
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    change |M.val.det| * z.im / Complex.normSq δ = _
    rw [M.property,abs_one,one_mul]
  have hSub : ((M • z : ℍ) : ℂ) - 1 = (z : ℂ) / δ := by
    rw [openingMatrix_smul_coe]
    unfold openingMobius
    rw [←hδForm]
    field_simp [hδ]
    rw [hδForm]
    push_cast
    ring
  change Complex.normSq (((M • z : ℍ) : ℂ) - 1) / (M • z).im = _
  rw [hSub,hIm,Complex.normSq_div]
  field_simp [(Complex.normSq_pos.mpr hδ).ne', z.im_ne_zero]

/-- The identical origin horocycle is paired across the two old lower
ends by either coherent SL sign of the new boundary generator. -/
theorem opening_signed_origin_horocycle_image (d b : ℝ) (A : SL(2,ℝ))
    (hA : A = openingMatrix d ∨ A = -openingMatrix d) :
    (fun z : ℍ => A • z) '' {z | Complex.normSq (z : ℂ) = b*z.im} =
      {z : ℍ | Complex.normSq ((z : ℂ)-1) = b*z.im} := by
  have hAct (z : ℍ) : A • z = openingMatrix d • z := by
    rcases hA with rfl|rfl
    · rfl
    · exact UpperHalfPlane.neg_smul (openingMatrix d) z
  have hPair (z : ℍ) :
      Complex.normSq (((A • z : ℍ) : ℂ)-1) = b*(A • z).im ↔
        Complex.normSq (z : ℂ) = b*z.im := by
    rw [hAct z]
    calc
      _ ↔ Complex.normSq (((openingMatrix d • z : ℍ) : ℂ)-1) /
          (openingMatrix d • z).im = b := (div_eq_iff (openingMatrix d • z).im_ne_zero).symm
      _ ↔ Complex.normSq (z : ℂ) / z.im = b := by rw [opening_origin_horocycle_parameter]
      _ ↔ _ := div_eq_iff z.im_ne_zero
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (hPair z).mpr hz
  · intro hw
    let z := A⁻¹ • w
    have hz : A • z = w := smul_inv_smul A w
    exact ⟨z,(hPair z).mp (hz.symm ▸ hw),hz⟩

end WP.V5.CuspOpening
