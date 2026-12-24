import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNLogLambdaPullback
import Mathlib.MeasureTheory.Function.Jacobian

/-! The physical cuff contractions give the Lebesgue density of each
injective original marked FN chart in its actual cubic log-lambda ratios. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal MatrixGroups Topology

namespace WP.V5.Brownian.BC

local notation "Coord(" ι ")" => ((ι ⊕ ι) → ℝ)

/-- Local change of variables for the original marked FN volume.
Every derivative column is the corresponding pair of genuine physical
cubic log-ratio variations. The actual cuff contractions fix their
mixed and twist blocks. -/
theorem actual_origin_fn_log_ratios_chart_pushforward {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : (ι ⊕ ι) ≃ Fin 2 × κ)
    (U : Set (Coord(ι))) (hU : MeasurableSet U)
    (f : Coord(ι) → Coord(ι)) (hinj : InjOn f U)
    (D : Coord(ι) → (Coord(ι) →L[ℝ] Coord(ι)))
    (hD : ∀ x ∈ U, HasFDerivWithinAt f (D x) U x)
    (v : Coord(ι) → (ι ⊕ ι) → κ → Fin 3 → ℝ)
    (hColumn : ∀ x ∈ U, ∀ a b : ι ⊕ ι,
      D x (Pi.single b 1) a = actualOriginLogRatioVariationMatrix (v x) (e a) b)
    (s : Coord(ι) → ι → ℝ) (hs : ∀ x ∈ U, ∀ i, (s x i) ^ 2 = 1)
    (hLength : ∀ x ∈ U, ∀ i j : ι, ∑ t,
      actualOriginCyclicLogLambdaPair (v x (.inr i) t) (v x (.inl j) t) =
        -(Matrix.diagonal (s x)) i j)
    (hTwist : ∀ x ∈ U, ∀ i j : ι, ∑ t,
      actualOriginCyclicLogLambdaPair (v x (.inr i) t) (v x (.inr j) t) = 0) :
    ((volume : Measure (Coord(ι))).restrict U).map f =
      (2 : ℝ≥0∞)^Fintype.card κ • volume.restrict (f '' U) := by
  let C := (2 : ℝ≥0∞)^Fintype.card κ
  let ρ (x : Coord(ι)) := ENNReal.ofReal |(D x).det|
  have hReal (x : Coord(ι)) (hx : x ∈ U) : |(D x).det| = ((2 : ℝ)^Fintype.card κ)⁻¹ := by
    rw [show (D x).det = (LinearMap.toMatrix (Pi.basisFun ℝ (ι ⊕ ι))
      (Pi.basisFun ℝ (ι ⊕ ι)) (D x).toLinearMap).det from
        (LinearMap.det_toMatrix _ _).symm]
    have hM : LinearMap.toMatrix (Pi.basisFun ℝ (ι ⊕ ι)) (Pi.basisFun ℝ (ι ⊕ ι))
        (D x).toLinearMap = (actualOriginLogRatioVariationMatrix (v x)).submatrix e id := by
      ext a b
      simpa only [LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply,
        ContinuousLinearMap.coe_coe,Matrix.submatrix_apply,id_eq] using hColumn x hx a b
    rw [hM]
    exact actual_origin_fn_log_ratio_forward_jacobian e (v x) (s x)
      (hs x hx) (hLength x hx) (hTwist x hx)
  have hρ : ρ =ᵐ[(volume : Measure (Coord(ι))).restrict U] (fun _ => C⁻¹) := by
    filter_upwards [ae_restrict_mem hU] with p hp
    change ENNReal.ofReal |(D p).det| = C⁻¹
    rw [hReal p hp,ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num)]
    simp [C]
  have hCont : ContinuousOn f U := fun x hx => (hD x hx).continuousWithinAt
  have hm : AEMeasurable f ((volume : Measure (Coord(ι))).restrict U) := hCont.aemeasurable hU
  have hChange := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure (Coord(ι)))
    hU.nullMeasurableSet hD hinj
  change Measure.map f (((volume : Measure (Coord(ι))).restrict U).withDensity ρ) = _ at hChange
  rw [withDensity_congr_ae hρ,withDensity_const,Measure.map_smul _ hm] at hChange
  have h0 : C ≠ 0 := by dsimp [C]; positivity
  have hTop : C ≠ ∞ := by dsimp [C]; finiteness
  have hResult := congrArg (fun ν : Measure (Coord(ι)) => C • ν) hChange
  simpa only [smul_smul,ENNReal.mul_inv_cancel h0 hTop,one_smul] using hResult

set_option linter.unusedFintypeInType false in
-- The finite normed product is needed to differentiate the marked coordinate line.
/-- A coordinate derivative is read directly from the genuine varying
log-lambdas on the three sides of the marked source cubic. -/
theorem actual_origin_fn_log_ratio_derivative_of_physical_rows {ι κ : Type*}
    [Fintype ι] (e : (ι ⊕ ι) ≃ Fin 2 × κ)
    (f : Coord(ι) → Coord(ι)) (x w : Coord(ι)) (D : Coord(ι) →L[ℝ] Coord(ι))
    (hD : HasFDerivAt f D x)
    (R : κ → Fin 3 → ℝ → SL(2, ℝ)) (v : κ → Fin 3 → ℝ)
    (hPhysical : ∀ t k, HasDerivAt
      (fun a => Real.log (actualOriginPhysicalLambda (R t k a) (R t (k + 1) a))) (v t k) 0)
    (a : ι ⊕ ι)
    (hRead : let t := (e a).2
      let k : Fin 3 := if (e a).1 = 0 then 1 else 2
      (fun b : ℝ => f (x + b • w) a) =ᶠ[𝓝 0]
        fun b => Real.log (actualOriginPhysicalLambda (R t k b) (R t (k + 1) b)) -
          Real.log (actualOriginPhysicalLambda (R t 0 b) (R t 1 b))) :
    D w a = if (e a).1 = 0 then v (e a).2 1 - v (e a).2 0 else v (e a).2 2 - v (e a).2 0 := by
  let g (z : ℝ) := x + z • w
  have hG : HasDerivAt g w 0 := by
    have h := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const w)
    change HasDerivAt g (0 + 1 • w) 0 at h
    simpa only [one_smul,zero_add] using h
  have hBase := hD.comp_hasDerivAt_of_eq 0 hG (by simp [g])
  let p : Coord(ι) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) a
  have hProj : HasDerivAt (fun b : ℝ => f (x + b • w) a) (D w a) 0 :=
    p.hasFDerivAt.comp_hasDerivAt 0 hBase
  let t := (e a).2
  let k : Fin 3 := if (e a).1 = 0 then 1 else 2
  have h := (hPhysical t k).sub (hPhysical t 0)
  have h₂ : HasDerivAt (fun b : ℝ => f (x + b • w) a) (v t k - v t 0) 0 :=
    h.congr_of_eventuallyEq hRead
  by_cases hk : (e a).1 = 0
  · simpa [t,k,hk] using hProj.unique h₂
  · simpa [t,k,hk] using hProj.unique h₂

end WP.V5.Brownian.BC
