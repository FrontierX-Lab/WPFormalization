import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevCoordinate
import Mathlib.Analysis.Matrix.Normed

/-! Kapaev's literal Lax matrices on the SAME actual scalar family, without spectral solutions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveKapaevActual
open Complex Matrix
open scoped Matrix.Norms.Elementwise

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

/-- The spectral matrix in Kapaev (2.1a), with z=y' and the actual normalized y. -/
def actualLaxA (k : ℤ) (lam x : ℂ) : Mat2 :=
  !![-deriv (actualKapaevY k) x,
      2 * lam ^ 2 + 2 * actualKapaevY k x * lam + x + 2 * (actualKapaevY k x) ^ 2;
    2 * (lam - actualKapaevY k x), deriv (actualKapaevY k) x]

/-- The deformation matrix U in Kapaev (2.1b), named B here. -/
def actualLaxB (k : ℤ) (lam x : ℂ) : Mat2 :=
  !![0, lam + 2 * actualKapaevY k x; 1, 0]

/-- The actual Hamiltonian appearing in the spectral polynomial and Kapaev (2.14). -/
def actualKapaevH (k : ℤ) (x : ℂ) : ℂ :=
  (deriv (actualKapaevY k) x) ^ 2 / 2 - 2 * (actualKapaevY k x) ^ 3 - x * actualKapaevY k x

/-- A genuine derivative of the actual matrix function on the true pullback regular locus. -/
lemma actualLaxA_hasDerivAt_x {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k) (lam : ℂ) :
    HasDerivAt (fun z => actualLaxA k lam z)
      !![-(6 * (actualKapaevY k x) ^ 2 + x),
          2 * lam * deriv (actualKapaevY k) x + 1 +
            4 * actualKapaevY k x * deriv (actualKapaevY k) x;
        -2 * deriv (actualKapaevY k) x, 6 * (actualKapaevY k x) ^ 2 + x] x := by
  have ha := (actualKapaevY_analytic_iff k x).mpr hx
  have hy := ha.differentiableAt.hasDerivAt
  have hv : HasDerivAt (deriv (actualKapaevY k)) (6 * (actualKapaevY k x) ^ 2 + x) x := by
    rw [← actualKapaevY_ode hx]
    exact ha.deriv.differentiableAt.hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact hv.neg
  · change HasDerivAt (fun z => 2 * lam ^ 2 + 2 * actualKapaevY k z * lam + z +
        2 * (actualKapaevY k z) ^ 2)
        (2 * lam * deriv (actualKapaevY k) x + 1 +
          4 * actualKapaevY k x * deriv (actualKapaevY k) x) x
    apply ((((hasDerivAt_const x (2 * lam ^ 2)).add
      ((hy.const_mul 2).mul_const lam)).add (hasDerivAt_id x)).add
      ((hy.pow 2).const_mul 2)).congr_deriv
    ring
  · change HasDerivAt (fun z => 2 * (lam - actualKapaevY k z))
      (-2 * deriv (actualKapaevY k) x) x
    convert ((hasDerivAt_const x lam).sub hy).const_mul 2 using 1
    ring
  · exact hv

lemma actualLaxB_hasDerivAt_lambda (k : ℤ) (x lam : ℂ) :
    HasDerivAt (fun μ => actualLaxB k μ x) !![0, 1; 0, 0] lam := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact hasDerivAt_const _ _
  · exact (hasDerivAt_id lam).add_const _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

/-- Compatibility is PROVED from the actual PI equation, not a flatness field supplied as input. -/
theorem actualLax_flatness {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k) (lam : ℂ) :
    deriv (fun z => actualLaxA k lam z) x - deriv (fun μ => actualLaxB k μ x) lam +
      actualLaxA k lam x * actualLaxB k lam x - actualLaxB k lam x * actualLaxA k lam x = 0 := by
  have hA := (actualLaxA_hasDerivAt_x hx lam).deriv
  have hB := (actualLaxB_hasDerivAt_lambda k x lam).deriv
  rw [hA, hB]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualLaxA, actualLaxB] <;> ring

/-- The Hamiltonian derivative uses the same actual regular point and actual scalar equation. -/
theorem actualKapaevH_hasDerivAt {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k) :
    HasDerivAt (actualKapaevH k) (-actualKapaevY k x) x := by
  have ha := (actualKapaevY_analytic_iff k x).mpr hx
  have hy := ha.differentiableAt.hasDerivAt
  have hv : HasDerivAt (deriv (actualKapaevY k)) (6 * (actualKapaevY k x) ^ 2 + x) x := by
    rw [← actualKapaevY_ode hx]
    exact ha.deriv.differentiableAt.hasDerivAt
  convert (((hv.pow 2).div_const 2).sub ((hy.pow 3).const_mul 2)).sub
    ((hasDerivAt_id x).mul hy) using 1
  · rfl
  · simp only [id_eq]
    ring

lemma actualLaxA_trace (k : ℤ) (lam x : ℂ) : Matrix.trace (actualLaxA k lam x) = 0 := by
  simp [actualLaxA, Matrix.trace, Fin.sum_univ_two]

lemma actualLaxB_trace (k : ℤ) (lam x : ℂ) : Matrix.trace (actualLaxB k lam x) = 0 := by
  simp [actualLaxB, Matrix.trace, Fin.sum_univ_two]

/-- The spectral identity is algebraic at all values; analytic uses remain on the regular set. -/
theorem actualLaxA_det (k : ℤ) (lam x : ℂ) :
    Matrix.det (actualLaxA k lam x) = -(4 * lam ^ 3 + 2 * x * lam + 2 * actualKapaevH k x) := by
  simp only [actualLaxA, Matrix.det_fin_two]
  dsimp [actualKapaevH]
  ring

end WP.Analysis.PainleveKapaevActual
