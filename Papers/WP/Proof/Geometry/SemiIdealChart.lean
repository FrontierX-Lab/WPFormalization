import Papers.WP.Proof.Geometry.CayleyAreaChange
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open scoped UpperHalfPlane ENNReal
open Set MeasureTheory

namespace WP.Geometry.HyperbolicGaussBonnet

/-- Coordinates above a semicircle centered at the real number c.
The second coordinate is logarithmic height above that semicircle. -/
def fanPair (c R : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (c + R * Real.cos p.1, R * Real.sin p.1 * Real.exp p.2)

def fanPairFDeriv (R : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-R * Real.sin p.1, 0;
      R * Real.cos p.1 * Real.exp p.2, R * Real.sin p.1 * Real.exp p.2]).toContinuousLinearMap

theorem hasFDerivAt_fanPair (c R : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fanPair c R) (fanPairFDeriv R p) p := by
  unfold fanPairFDeriv
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk (𝕜 := ℝ)
    ((((Real.hasDerivAt_cos p.1).comp_hasFDerivAt p hasFDerivAt_fst).const_mul R).const_add c)
    ((((Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hasFDerivAt_fst).const_mul R).mul
      ((Real.hasDerivAt_exp p.2).comp_hasFDerivAt p hasFDerivAt_snd)) using 2 <;>
    simp [fanPair, smul_smul, add_comm, neg_smul]
  all_goals ext <;> simp <;> ring

theorem det_fanPairFDeriv (R : ℝ) (p : ℝ × ℝ) :
    (fanPairFDeriv R p).det = -(R * Real.sin p.1) ^ 2 * Real.exp p.2 := by
  simp only [fanPairFDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  ring

theorem fanPair_injOn (c R : ℝ) (hR : 0 < R) :
    Set.InjOn (fanPair c R) ((Ioo 0 Real.pi) ×ˢ (univ : Set ℝ)) := by
  intro p hp q hq he
  have hx : p.1 = q.1 := by
    apply Real.strictAntiOn_cos.injOn ⟨hp.1.1.le, hp.1.2.le⟩ ⟨hq.1.1.le, hq.1.2.le⟩
    have h := congrArg Prod.fst he
    dsimp [fanPair] at h
    exact mul_left_cancel₀ hR.ne' (add_left_cancel h)
  have hy : p.2 = q.2 := by
    apply Real.exp_injective
    have h := congrArg Prod.snd he
    dsimp [fanPair] at h
    rw [← hx] at h
    exact mul_left_cancel₀ (mul_ne_zero hR.ne' (Real.sin_pos_of_mem_Ioo hp.1).ne') h
  exact Prod.ext hx hy

theorem fanPair_im_pos (c R : ℝ) (hR : 0 < R) (p : ℝ × ℝ)
    (hp : p.1 ∈ Ioo 0 Real.pi) : 0 < (fanPair c R p).2 :=
  mul_pos (mul_pos hR (Real.sin_pos_of_mem_Ioo hp)) (Real.exp_pos _)

/-- The genuine Euclidean determinant cancels the Poincare y^-2 density,
leaving precisely exp(-t), independent of circle radius and angle. -/
theorem fanPair_density_jacobian (c R : ℝ) (hR : 0 < R) (p : ℝ × ℝ)
    (hp : p.1 ∈ Ioo 0 Real.pi) :
    |(fanPairFDeriv R p).det| * (1 / (fanPair c R p).2 ^ 2) = Real.exp (-p.2) := by
  have hs := (Real.sin_pos_of_mem_Ioo hp).ne'
  rw [det_fanPairFDeriv, abs_mul, abs_neg, abs_pow, abs_of_pos (mul_pos hR
    (Real.sin_pos_of_mem_Ioo hp)), abs_of_pos (Real.exp_pos _), Real.exp_neg]
  dsimp only [fanPair]
  field_simp [hR.ne', hs, Real.exp_ne_zero]

end WP.Geometry.HyperbolicGaussBonnet
