import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreConformalEnergy

/-! A four-form contracted against the two oriented vertical basis vectors
depends only on the base components of its two remaining arguments. -/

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

private theorem expand (L : (E × ℂ) →ₗ[ℝ] ℝ) (z : ℂ) :
    L (ver E z) = z.re * L a + z.im * L b := by
  have he : z.re • a + z.im • b = ver E z := by
    apply Prod.ext
    · simp [ver]
    · simp [ver, Complex.real_smul, Complex.re_add_im]
  exact (congrArg L he).symm.trans (by rw [map_add, map_smul, map_smul]; rfl)

variable (W : (E × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ) (u v : E × ℂ)

theorem vertical (z w : ℂ) :
    W ![u, v, ver E z, ver E w] =
      (z.re * w.im - z.im * w.re) * W ![u, v, a, b] := by
  have h₁ (x : E × ℂ) : W ![u, v, ver E z, x] =
      z.re * W ![u, v, a, x] + z.im * W ![u, v, b, x] := by
    let L := W.toMultilinearMap.toLinearMap ![u, v, a, x] 2
    have he (y : E × ℂ) : L y = W ![u, v, y, x] := by
      change W (Function.update ![u, v, a, x] 2 y) = _
      congr 1
      funext i
      fin_cases i <;> rfl
    simpa only [he] using expand L z
  have h₂ (x : E × ℂ) : W ![u, v, x, ver E w] =
      w.re * W ![u, v, x, a] + w.im * W ![u, v, x, b] := by
    let L := W.toMultilinearMap.toLinearMap ![u, v, x, a] 3
    have he (y : E × ℂ) : L y = W ![u, v, x, y] := by
      change W (Function.update ![u, v, x, a] 3 y) = _
      congr 1
      funext i
      fin_cases i <;> rfl
    simpa only [he] using expand L w
  have hs : W ![u, v, b, a] = -W ![u, v, a, b] := by
    have he := W.map_swap ![u, v, a, b] (show (2 : Fin 4) ≠ 3 by decide)
    rw [show ![u, v, a, b] ∘ Equiv.swap 2 3 = ![u, v, b, a] by
      funext i
      fin_cases i <;> rfl] at he
    exact he
  rw [h₁, h₂, h₂, hs,
    W.map_eq_zero_of_eq ![u, v, a, a] (i := 2) (j := 3) rfl (by decide),
    W.map_eq_zero_of_eq ![u, v, b, b] (i := 2) (j := 3) rfl (by decide)]
  ring

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
