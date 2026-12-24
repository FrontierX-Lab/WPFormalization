import Papers.WP.Proof.Geometry.JointCarrierFlux.CartesianFlux
import Papers.WP.Proof.Geometry.CyclicCoordinateArea

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.JointCarrierFlux

/-- A genuine bounded divergence-one covector in the existing cyclic chart
(t,u)=(x/y,log y). It is the Fermi sinh(r) ds form expressed in these coordinates.
Only the explicit coordinate formula is used here, not a model-field premise. -/
theorem cyclic_covector_abs_le_coordinate_speed (t dt du : ℝ) :
    |t^2/(1+t^2)*dt+t*du| ≤ Real.sqrt ((dt+t*du)^2+du^2) := by
  let d : ℝ := 1+t^2
  have hd : 0 < d := by dsimp [d]; positivity
  let A : ℝ := t^2/d
  let B : ℝ := t/d
  let X : ℝ := dt+t*du
  let Y : ℝ := du
  have hc : A^2+B^2=t^2/d := by
    dsimp [A,B,d]
    field_simp
    ring
  have hc1 : A^2+B^2≤1 := by rw [hc];exact (div_le_one hd).mpr (by dsimp [d];linarith)
  have he : t^2/(1+t^2)*dt+t*du=A*X+B*Y := by
    dsimp [A,B,X,Y,d]
    field_simp
    ring
  have hn : 0≤X^2+Y^2 := by positivity
  have hs : (A*X+B*Y)^2≤X^2+Y^2 := by
    calc
      _≤(A^2+B^2)*(X^2+Y^2) := by nlinarith [sq_nonneg (A*Y-B*X)]
      _≤1*(X^2+Y^2) := mul_le_mul_of_nonneg_right hc1 hn
      _=_ := one_mul _
  rw [he]
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,Real.sq_sqrt hn]
  exact hs

/-- Its standard coordinate curl is exactly the unit area density of this
same existing cyclic chart. -/
theorem cyclic_covector_curl (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => q.1) p (1,0) -
      fderiv ℝ (fun q : ℝ × ℝ => q.1^2/(1+q.1^2)) p (0,1) = 1 := by
  let f : ℝ → ℝ := fun r => r^2/(1+r^2)
  have hf : DifferentiableAt ℝ f p.1 :=
    (differentiableAt_id.pow 2).div
      ((differentiableAt_id.pow 2).const_add 1) (by dsimp;positivity)
  change fderiv ℝ Prod.fst p (1,0) - fderiv ℝ (f ∘ Prod.fst) p (0,1)=1
  rw [fderiv_comp p hf differentiableAt_fst]
  simp [fderiv_fst]

/-- The exact covector vanishes on the actual coordinate waist t=0. A
separate geometric dictionary must identify any physical cuff with that waist. -/
theorem cyclic_covector_zero_waist (dt du : ℝ) :
    (0 : ℝ)^2/(1+0^2)*dt+0*du = 0 := by norm_num

/-- The coefficients descend under the true u-translation action, independently
of a choice of period. This supplies no claim that a face has this deck group. -/
theorem cyclic_covector_translation_invariant (p : ℝ × ℝ) (L : ℝ) :
    (((p.1,p.2+L) : ℝ × ℝ).1^2/(1+((p.1,p.2+L) : ℝ × ℝ).1^2),
      ((p.1,p.2+L) : ℝ × ℝ).1) = (p.1^2/(1+p.1^2),p.1) := rfl

open scoped UpperHalfPlane
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

/-- The already-existing actual upper-half-plane inverse chart has exactly
this derivative; no chosen coordinate speed is substituted for its derivative. -/
theorem inverse_cyclic_chart_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => ((planeCoordinates.symm q : ℍ) : ℂ))
      (Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L inversePairFDeriv p) p := by
  have h := Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp p
    (hasFDerivAt_inversePair p)
  convert h using 1
  funext q
  apply Complex.ext <;> rfl

/-- Pointwise bound using the ACTUAL inverse cyclic chart's derivative and
actual Poincare height. Metric variation/arclength on a face is still separate. -/
theorem cyclic_covector_abs_le_actual_chart_speed (p v : ℝ × ℝ) :
    |p.1^2/(1+p.1^2)*v.1+p.1*v.2| ≤
      ‖fderiv ℝ (fun q : ℝ × ℝ => ((planeCoordinates.symm q : ℍ) : ℂ)) p v‖ /
        (planeCoordinates.symm p).im := by
  have hm : inversePairFDeriv p v =
      (Real.exp p.2*(v.1+p.1*v.2),Real.exp p.2*v.2) := by
    unfold inversePairFDeriv
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    ext
    · simp
      ring
    · simp
  rw [(inverse_cyclic_chart_hasFDerivAt p).fderiv]
  simp only [ContinuousLinearMap.comp_apply,hm]
  have he : Complex.equivRealProdCLM.symm
      (Real.exp p.2*(v.1+p.1*v.2),Real.exp p.2*v.2) =
      (Real.exp p.2 : ℂ)*((v.1+p.1*v.2 : ℝ)+ (v.2 : ℂ)*Complex.I) := by
    apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  change |p.1^2/(1+p.1^2)*v.1+p.1*v.2| ≤
    ‖Complex.equivRealProdCLM.symm
      (Real.exp p.2*(v.1+p.1*v.2),Real.exp p.2*v.2)‖ / Real.exp p.2
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
  have hn : ‖((v.1+p.1*v.2 : ℝ) : ℂ)+ (v.2 : ℂ)*Complex.I‖ =
      Real.sqrt ((v.1+p.1*v.2)^2+v.2^2) := by
    rw [Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply,pow_two]
  rw [hn]
  exact cyclic_covector_abs_le_coordinate_speed _ _ _

end WP.V5.Stage1.JointCarrierFlux
