import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFourShuffle
import Papers.WP.Proof.Analysis.Cohomology.ActualRealContinuousWedge

/-! The six terms, including all signs, for the actual real shuffle wedge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Equiv WP.Geometry.Cohomology
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.FibreIntegral.Four

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α β : E [⋀^Fin 2]→L[ℝ] ℝ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem pair (f : Fin 2 → E) : f = ![f 0, f 1] := by
  funext i
  fin_cases i <;> rfl

private theorem interchange (x y : E) : α ![y, x] = -α ![x, y] := by
  have h := α.toAlternatingMap.map_swap ![x, y] (show (0 : Fin 2) ≠ 1 by decide)
  rw [pair (![x, y] ∘ swap (0 : Fin 2) 1)] at h
  exact h

def term (v : Fin 4 → E) (s : Q) : ℝ :=
  (LinearMap.mul' ℝ ℝ) ((AlternatingMap.domCoprod.summand
    α.toAlternatingMap β.toAlternatingMap s) (v ∘ finSumFinEquiv))

theorem expand (v : Fin 4 → E) :
    actualRealContinuousWedge 2 2 α β v = ∑ i : Fin 6, term α β v (index i) := by
  change actualRealExteriorShuffleProduct 2 2 α.toAlternatingMap β.toAlternatingMap v = _
  rw [actualRealExteriorShuffleProduct_apply, AlternatingMap.domDomCongr_apply,
    LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum]
  exact (Equiv.sum_comp enumerate (term α β v)).symm

def coordinate (v : Fin 4 → E) (s : Perm I) (i : I) : E := v (finSumFinEquiv (s i))

theorem term_value (v : Fin 4 → E) (i : Fin 6) :
    term α β v (index i) =
      Perm.sign (rep i) • (α ![coordinate v (rep i) a, coordinate v (rep i) b] *
        β ![coordinate v (rep i) c, coordinate v (rep i) d]) := by
  simp only [term, index, AlternatingMap.domCoprod.summand_mk'', _root_.smul_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply]
  let L (j : Fin 2) := coordinate v (rep i) (.inl j)
  let R (j : Fin 2) := coordinate v (rep i) (.inr j)
  change (LinearMap.mul' ℝ ℝ) (Perm.sign (rep i) • (α L ⊗ₜ[ℝ] β R)) = _
  rw [Units.smul_def, map_zsmul, LinearMap.mul'_apply, pair L, pair R]
  rfl

theorem signs : ∀ i, Perm.sign (rep i) =
    ![1, -1, -1, -1, -1, 1] i := by
  intro i
  fin_cases i <;> simp [rep, a, b, c, d]

set_option maxHeartbeats 800000 in
-- Read each representative with its intrinsic order on the two chosen pairs.
theorem wedge (u v x y : E) :
    actualRealContinuousWedge 2 2 α β ![u, v, x, y] =
      α ![u, v] * β ![x, y] - α ![u, x] * β ![v, y] + α ![u, y] * β ![v, x] +
        α ![v, x] * β ![u, y] - α ![v, y] * β ![u, x] + α ![x, y] * β ![u, v] := by
  rw [expand]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    term_value, signs]
  change (1 : ℤˣ) • (α ![u, v] * β ![x, y]) +
    ((-1 : ℤˣ) • (α ![u, x] * β ![v, y]) +
    ((-1 : ℤˣ) • (α ![u, y] * β ![x, v]) +
    ((-1 : ℤˣ) • (α ![x, v] * β ![u, y]) +
    ((-1 : ℤˣ) • (α ![y, v] * β ![x, u]) +
    (1 : ℤˣ) • (α ![x, y] * β ![u, v]))))) = _
  rw [interchange β v x, interchange α v x, interchange α v y, interchange β u x]
  simp [Units.smul_def]
  ring

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.FibreIntegral.Four
