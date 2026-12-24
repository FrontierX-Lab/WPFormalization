import Papers.WP.Proof.Geometry.SLTwoIdealKleinTransport
import Papers.WP.Proof.Geometry.ExtendedKleinBoundary

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
open WP.Geometry.HyperbolicDirichlet

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The actual ideal Klein coordinate of a nonzero real column, exactly the
rational formula appearing in the genuine SL action at0/infinity. -/
def idealColumn (x y : ℝ) : ℂ :=
  ⟨2 * x * y / (x ^ 2 + y ^ 2), (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2)⟩

def idealLiftX (w : ℂ) : ℝ := if w = Complex.I then 1 else w.re / (1 - w.im)
def idealLiftY (w : ℂ) : ℝ := if w = Complex.I then 0 else 1

theorem idealColumn_one (x : ℝ) : idealColumn x 1 = extendedKlein (x : ℂ) := by
  apply Complex.ext <;> simp [idealColumn, extendedKlein]

theorem idealLift_normSq_pos (w : ℂ) : 0 < idealLiftX w ^ 2 + idealLiftY w ^ 2 := by
  by_cases h : w = Complex.I
  · simp [idealLiftX, idealLiftY, h]
  · simp only [idealLiftX, idealLiftY, ite_eq_right h, one_pow]
    positivity

theorem idealColumn_lift (w : ℂ) (hw : ‖w‖ = 1) :
    idealColumn (idealLiftX w) (idealLiftY w) = w := by
  by_cases h : w = Complex.I
  · subst w
    apply Complex.ext <;> norm_num [idealLiftX, idealLiftY, idealColumn]
  · simp only [idealLiftX, idealLiftY, ite_eq_right h, idealColumn_one]
    exact real_boundary_preimage w hw h

theorem idealLift_det_ne_zero (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) :
    idealLiftX v * idealLiftY u - idealLiftX u * idealLiftY v ≠ 0 := by
  by_cases hui : u = Complex.I
  · have hvi : v ≠ Complex.I := fun h => hne (hui.trans h.symm)
    simp [idealLiftX, idealLiftY, hui, hvi]
  by_cases hvi : v = Complex.I
  · simp [idealLiftX, idealLiftY, hui, hvi]
  simp only [idealLiftX, idealLiftY, ite_eq_right hui, ite_eq_right hvi, mul_one]
  intro he
  have hratio : v.re / (1 - v.im) = u.re / (1 - u.im) := sub_eq_zero.mp he
  apply hne
  rw [← real_boundary_preimage u hu hui, ← real_boundary_preimage v hv hvi, hratio]

/-- An actual determinant-one matrix. Both ideal lifts are real columns; normalizing
the first by their nonzero determinant preserves its projective endpoint. -/
def arbitraryIdealFrame (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) :
    SL(2, ℝ) :=
  let δ := idealLiftX v * idealLiftY u - idealLiftX u * idealLiftY v
  ⟨!![idealLiftX v / δ, idealLiftX u; idealLiftY v / δ, idealLiftY u], by
    rw [Matrix.det_fin_two]
    change idealLiftX v / δ * idealLiftY u - idealLiftX u * (idealLiftY v / δ) = 1
    have hd : δ ≠ 0 := idealLift_det_ne_zero u v hu hv hne
    field_simp
    ring⟩

theorem idealColumn_div (x y d : ℝ) (hxy : 0 < x ^ 2 + y ^ 2) (hd : d ≠ 0) :
    idealColumn (x / d) (y / d) = idealColumn x y := by
  have hs : (x / d) ^ 2 + (y / d) ^ 2 = (x ^ 2 + y ^ 2) / d ^ 2 := by ring
  have hd₂ : d ^ 2 ≠ 0 := pow_ne_zero _ hd
  have hn : (x ^ 2 + y ^ 2) / d ^ 2 ≠ 0 := div_ne_zero hxy.ne' hd₂
  apply Complex.ext <;> simp only [idealColumn, hs] <;> field_simp

theorem slKlein_neg_I_eq_idealColumn (S : SL(2, ℝ)) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) =
      idealColumn (S 0 1) (S 1 1) := by
  have hcol : S 0 1 ^ 2 + S 1 1 ^ 2 ≠ 0 := by
    have h := (slKleinDenom_ideal_pos S).1
    rw [slKleinDenom_neg_I] at h
    nlinarith
  unfold kleinAction fractionalAffine
  rw [slKleinDenom_neg_I, slKleinNumer_neg_I]
  apply Complex.ext <;> simp only [idealColumn, Complex.smul_re, Complex.smul_im,
    smul_eq_mul] <;> field_simp
  ring

theorem slKlein_I_eq_idealColumn (S : SL(2, ℝ)) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I =
      idealColumn (S 0 0) (S 1 0) := by
  have hcol : S 0 0 ^ 2 + S 1 0 ^ 2 ≠ 0 := by
    have h := (slKleinDenom_ideal_pos S).2
    rw [slKleinDenom_I] at h
    nlinarith
  unfold kleinAction fractionalAffine
  rw [slKleinDenom_I, slKleinNumer_I]
  apply Complex.ext <;> simp only [idealColumn, Complex.smul_re, Complex.smul_im,
    smul_eq_mul] <;> field_simp
  ring

theorem arbitraryIdealFrame_endpoints (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : u ≠ v) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (arbitraryIdealFrame u v hu hv hne))
        (-Complex.I) = u ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (arbitraryIdealFrame u v hu hv hne))
        Complex.I = v := by
  rw [slKlein_neg_I_eq_idealColumn, slKlein_I_eq_idealColumn]
  constructor
  · exact idealColumn_lift u hu
  · change idealColumn
      (idealLiftX v / (idealLiftX v * idealLiftY u - idealLiftX u * idealLiftY v))
      (idealLiftY v / (idealLiftX v * idealLiftY u - idealLiftX u * idealLiftY v)) = v
    rw [idealColumn_div _ _ _ (idealLift_normSq_pos v) (idealLift_det_ne_zero u v hu hv hne)]
    exact idealColumn_lift v hv

end WP.Geometry.HyperbolicGaussBonnet
