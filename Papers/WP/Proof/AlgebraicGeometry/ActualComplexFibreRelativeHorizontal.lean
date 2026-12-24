import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeDeterminant

/-! The contraction of a four-form with the fibre orientation transforms by
the real Jacobian even when the change of fibre coordinates varies with the base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "a" => ver E 1
local notation "b" => ver E Complex.I

private theorem split_vertical (L : (E × ℂ) →ₗ[ℝ] ℝ) (z : ℂ) :
    L (ver E z) = z.re * L a + z.im * L b := by
  have he : z.re • a + z.im • b = ver E z := by
    apply Prod.ext
    · simp [ver]
    · simp [ver, Complex.real_smul, Complex.re_add_im]
  exact (congrArg L he).symm.trans (by rw [map_add, map_smul, map_smul]; rfl)

variable (W : (E × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ) (u v : E × ℂ)


theorem horizontal :
    W ![u, v, a, b] = W ![hor u.1, hor v.1, a, b] := by
  have h1 : W ![u, v, a, b] = W ![hor u.1, v, a, b] := by
    let L := W.toMultilinearMap.toLinearMap ![u, v, a, b] 0
    have he (y : E × ℂ) : L y = W ![y, v, a, b] := by
      change W (Function.update ![u, v, a, b] 0 y) = _
      congr 1
      funext i
      fin_cases i <;> rfl
    have hv : L (ver E u.2) = 0 := by
      rw [split_vertical, he, he,
        W.map_eq_zero_of_eq ![a, v, a, b] (i := 0) (j := 2) rfl (by decide),
        W.map_eq_zero_of_eq ![b, v, a, b] (i := 0) (j := 3) rfl (by decide)]
      ring
    have hd : L u = L (hor u.1) + L (ver E u.2) := by
      rw [← map_add, show hor u.1 + ver E u.2 = u by simp [hor, ver]]
    rw [hv, add_zero, he, he] at hd
    exact hd
  have h2 : W ![hor u.1, v, a, b] = W ![hor u.1, hor v.1, a, b] := by
    let L := W.toMultilinearMap.toLinearMap ![hor u.1, v, a, b] 1
    have he (y : E × ℂ) : L y = W ![hor u.1, y, a, b] := by
      change W (Function.update ![hor u.1, v, a, b] 1 y) = _
      congr 1
      funext i
      fin_cases i <;> rfl
    have hv : L (ver E v.2) = 0 := by
      rw [split_vertical, he, he,
        W.map_eq_zero_of_eq ![hor u.1, a, a, b] (i := 1) (j := 2) rfl (by decide),
        W.map_eq_zero_of_eq ![hor u.1, b, a, b] (i := 1) (j := 3) rfl (by decide)]
      ring
    have hd : L v = L (hor v.1) + L (ver E v.2) := by
      rw [← map_add, show hor v.1 + ver E v.2 = v by simp [hor, ver]]
    rw [hv, add_zero, he, he] at hd
    exact hd
  exact h1.trans h2

theorem volume_change (L : ℂ →L[ℂ] ℂ) :
    W ![u, v, ver E (L 1), ver E (L Complex.I)] =
      |(L.restrictScalars ℝ).det| * W ![hor u.1, hor v.1, a, b] := by
  rw [vertical, horizontal W u v, Plane.determinant]
  have he : L Complex.I = Complex.I * L 1 := by simpa using L.map_smul Complex.I (1 : ℂ)
  rw [he]
  simp [Complex.normSq_apply]

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
