import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNTwistRowDerivative

/-! The first variation of any finite physical product of axial
motions adds their conjugated infinitesimal insertions. -/

noncomputable section
set_option autoImplicit false
open scoped MatrixGroups

namespace WP.V5.Brownian.BC

/-- Entrywise first variation of a genuine signed physical SL path. -/
def ActualOriginSLVariation (A : ℝ → SL(2, ℝ)) (a : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ r s, HasDerivAt (fun t => A t r s) (a r s) 0

/-- Product of exact physical SL derivative readouts. -/
theorem actual_origin_sl_variation_mul (A B : ℝ → SL(2, ℝ))
    (a b : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ActualOriginSLVariation A a) (hB : ActualOriginSLVariation B b) :
    ActualOriginSLVariation (fun t => A t * B t) (a*(B 0).val+(A 0).val*b) := by
  intro r s
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_two]
  convert (((hA r 0).mul (hB 0 s)).add ((hA r 1).mul (hB 1 s))) using 1
  ring

/-- At time zero, the derivatives of a finite list of normalized
physical insertions add in their common original frame. -/
theorem actual_origin_sl_variation_prod_add
    (L : List ((ℝ → SL(2, ℝ)) × Matrix (Fin 2) (Fin 2) ℝ))
    (hL : ∀ p ∈ L, p.1 0 = 1 ∧ ActualOriginSLVariation p.1 p.2) :
    (L.map (fun p => p.1 0)).prod = 1 ∧
      ActualOriginSLVariation (fun t => (L.map (fun p => p.1 t)).prod) (L.map Prod.snd).sum := by
  induction L with
  | nil =>
    refine ⟨rfl,fun r s => ?_⟩
    exact hasDerivAt_const (0 : ℝ) ((1 : SL(2, ℝ)) r s)
  | cons p L ih =>
    obtain ⟨hp,hVar⟩ := hL p (by simp)
    obtain ⟨hProd,hTail⟩ := ih (fun q hq => hL q (by simp [hq]))
    constructor
    · simp only [List.map_cons,List.prod_cons,hp,hProd,mul_one]
    · simp only [List.map_cons,List.prod_cons,List.sum_cons]
      have hRead := actual_origin_sl_variation_mul p.1 (fun t => (L.map (fun q => q.1 t)).prod)
        p.2 (L.map Prod.snd).sum hVar hTail
      rw [hProd,hp,Matrix.SpecialLinearGroup.coe_one,Matrix.mul_one,Matrix.one_mul] at hRead
      exact hRead

/-- Differentiating the original physical lambda reads the determinant
variation of the two genuine cusp rows divided by the original minor. -/
theorem actual_origin_log_lambda_variation_of_cusp_rows
    (A B : ℝ → SL(2, ℝ)) (a b : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ActualOriginSLVariation A a) (hB : ActualOriginSLVariation B b)
    (hMinor : (A 0) 1 0 * (B 0) 1 1 - (A 0) 1 1 * (B 0) 1 0 ≠ 0) :
    let M := (A 0) 1 0 * (B 0) 1 1 - (A 0) 1 1 * (B 0) 1 0
    let D := a 1 0 * (B 0) 1 1 + (A 0) 1 0 * b 1 1 -
      (a 1 1 * (B 0) 1 0 + (A 0) 1 1 * b 1 0)
    HasDerivAt (fun t => Real.log (actualOriginPhysicalLambda (A t) (B t))) (D/M) 0 := by
  intro M D
  let f (t : ℝ) := (A t) 1 0 * (B t) 1 1 - (A t) 1 1 * (B t) 1 0
  have hF : HasDerivAt f D 0 := ((hA 1 0).mul (hB 1 1)).sub ((hA 1 1).mul (hB 1 0))
  have he (t : ℝ) : Real.log (actualOriginPhysicalLambda (A t) (B t)) = Real.log (f t) :=
    Real.log_abs (f t)
  simp_rw [he]
  have hCom := (Real.hasDerivAt_log hMinor).comp 0 hF
  simpa only [M,Function.comp_def,div_eq_mul_inv,mul_comm] using hCom

end WP.V5.Brownian.BC
