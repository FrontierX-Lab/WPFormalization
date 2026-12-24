import Papers.WP.Proof.Spectral.Huang.AmbientSource.TruncationArea
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Multiplication by the actual cutoff indicator, and its action on the
orthogonal projection onto the globally normalized constants in J.6(v). -/

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral.DetectorProof Set MeasureTheory
open scoped ENNReal

section Indicator

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {E : Set M}

private def indicatorL2Fun (hE : MeasurableSet E) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (MemLp.indicator hE (Lp.memLp f)).toLp (E.indicator f)

private theorem indicatorL2Fun_ae (hE : MeasurableSet E) (f : Lp ℂ 2 μ) :
    (indicatorL2Fun hE f : M → ℂ) =ᵐ[μ] E.indicator f :=
  (MemLp.indicator hE (Lp.memLp f)).coeFn_toLp

private def indicatorL2 (hE : MeasurableSet E) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := by
  let T : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := indicatorL2Fun hE
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [indicatorL2Fun_ae hE (f+g),indicatorL2Fun_ae hE f,
          indicatorL2Fun_ae hE g,Lp.coeFn_add f g,
          Lp.coeFn_add (indicatorL2Fun hE f) (indicatorL2Fun hE g)] with x hfg hf hg hAdd hIadd
        rw [hfg,hIadd,Pi.add_apply,hf,hg]
        by_cases hx : x ∈ E
        · simp only [indicator_of_mem hx]
          exact hAdd
        · simp [hx]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [indicatorL2Fun_ae hE (c • f),indicatorL2Fun_ae hE f,
          Lp.coeFn_smul c f,Lp.coeFn_smul c (indicatorL2Fun hE f)] with x hcf hf hSmul hIsmul
        by_cases hx : x ∈ E <;> simp [hx,hcf,hf,hSmul,hIsmul,Pi.smul_apply] }
  refine T.mkContinuous 1 (fun f => ?_)
  change ‖indicatorL2Fun hE f‖ ≤ 1 * ‖f‖
  unfold indicatorL2Fun
  rw [Lp.norm_toLp,Lp.norm_def,one_mul]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le f hE)

private theorem indicatorL2_inner (hE : MeasurableSet E) (f g : Lp ℂ 2 μ) :
    inner ℂ (indicatorL2 hE f) g = inner ℂ f (indicatorL2 hE g) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [indicatorL2Fun_ae hE f,indicatorL2Fun_ae hE g] with x hf hg
  change inner ℂ (indicatorL2Fun hE f x) (g x) = inner ℂ (f x) (indicatorL2Fun hE g x)
  rw [hf,hg]
  by_cases hx : x ∈ E <;> simp [hx]

end Indicator

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

/-- The spatial operator `χY` is literally multiplication by the
indicator of the original labeled width-one cusp truncation. -/
def actualTruncationCutoff (Y : ℝ) (hY : 1 ≤ Y) :
    Lp ℂ 2 (A.model g n X).surface.area →L[ℂ] Lp ℂ 2 (A.model g n X).surface.area :=
  indicatorL2 (actual_truncation_area A B W g n hs X Y hY).1

theorem actualTruncationCutoff_coe (Y : ℝ) (hY : 1 ≤ Y)
    (f : Lp ℂ 2 (A.model g n X).surface.area) :
    ((actualTruncationCutoff A B W g n hs X Y hY f) : _ → ℂ) =ᵐ[(A.model g n X).surface.area]
      (truncation A B W g n hs X Y).indicator f :=
  indicatorL2Fun_ae (actual_truncation_area A B W g n hs X Y hY).1 f

theorem actualTruncationCutoff_selfAdjoint (Y : ℝ) (hY : 1 ≤ Y) :
    IsSelfAdjoint (actualTruncationCutoff A B W g n hs X Y hY) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  exact indicatorL2_inner _ f g

/-- The untruncated normalized constant vector in the same physical L². -/
def sourceNormalizedConstant : Lp ℂ 2 (A.model g n X).surface.area :=
  indicatorConstLp 2 MeasurableSet.univ (A.model g n X).surface.finite_area
    (((Real.sqrt (surfaceArea g n))⁻¹ : ℝ) : ℂ)

include B in
theorem sourceNormalizedConstant_norm (hStable : WP.Stable g n) :
    ‖sourceNormalizedConstant A g n X‖ = 1 := by
  have hEuler : (2 : ℝ) < 2*(g : ℝ)+(n : ℝ) := by exact_mod_cast hStable
  have hA : 0 < surfaceArea g n := mul_pos (by positivity) (by linarith)
  have hMeasure : (A.model g n X).surface.area univ = ENNReal.ofReal (surfaceArea g n) :=
    (B.area_eq_source g n hStable X).symm.trans (B.actualArea g n hStable X)
  unfold sourceNormalizedConstant
  rw [norm_indicatorConstLp (by norm_num) (by norm_num),ENNReal.toReal_ofNat,
    ← Real.sqrt_eq_rpow,Measure.real_def,hMeasure,ENNReal.toReal_ofReal hA.le,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hA).ne'

private theorem actualTruncationCutoff_constant (L : ℝ) (Q : ℕ) (hL : 0 ≤ L)
    (hY : 1 ≤ truncationHeight L Q) :
    actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
      (sourceNormalizedConstant A g n X) = truncationConstantVector A B W g n hs X L Q hL := by
  apply Lp.ext
  let f := sourceNormalizedConstant A g n X
  let T := truncation A B W g n hs X (truncationHeight L Q)
  have hT : MeasurableSet T := (actual_truncation_area A B W g n hs X _ hY).1
  have hF : (f : _ → ℂ) =ᵐ[(A.model g n X).surface.area]
      fun _ => (((Real.sqrt (surfaceArea g n))⁻¹ : ℝ) : ℂ) := by
    simpa only [f,sourceNormalizedConstant,indicator_univ] using
      (indicatorConstLp_coeFn (s := univ) (p := 2)
        (hμs := (A.model g n X).surface.finite_area)
        (hs := MeasurableSet.univ) (c := (((Real.sqrt (surfaceArea g n))⁻¹ : ℝ) : ℂ)))
  have hV : (truncationConstantVector A B W g n hs X L Q hL : _ → ℂ) =ᵐ[
      (A.model g n X).surface.area]
      T.indicator (fun _ => (((Real.sqrt (surfaceArea g n))⁻¹ : ℝ) : ℂ)) :=
    indicatorConstLp_coeFn
  filter_upwards [indicatorL2Fun_ae hT f,hF,hV] with p hI hp hVp
  change indicatorL2Fun hT f p = _
  rw [hI,hVp]
  by_cases hpT : p ∈ T <;> simp [hpT,hp]

/-- The constant projection compressed by the actual χ on both sides is the
rank-one operator on the actual retained constant vector. -/
theorem actual_truncation_constant_projection_operator (L : ℝ) (Q : ℕ) (hL : 0 ≤ L)
    (hY : 1 ≤ truncationHeight L Q) :
    let C := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
    let c := sourceNormalizedConstant A g n X
    let v := truncationConstantVector A B W g n hs X L Q hL
    C.comp ((InnerProductSpace.rankOne ℂ c c).comp C) = InnerProductSpace.rankOne ℂ v v := by
  dsimp only
  let C := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
  let c := sourceNormalizedConstant A g n X
  let v := truncationConstantVector A B W g n hs X L Q hL
  have hCv : C c = v := actualTruncationCutoff_constant A B W g n hs X L Q hL hY
  apply ContinuousLinearMap.ext
  intro f
  change C (InnerProductSpace.rankOne ℂ c c (C f)) = InnerProductSpace.rankOne ℂ v v f
  rw [InnerProductSpace.rankOne_apply,InnerProductSpace.rankOne_apply,map_smul,hCv]
  have hInner : inner ℂ c (C f) = inner ℂ v f := by
    rw [← hCv]
    exact (indicatorL2_inner _ c f).symm
  rw [hInner]

include B in
/-- Orthogonal removal of the actual constant mode is contractive
on the original physical Hilbert space. -/
theorem source_constant_complement_opNorm_le_one (hStable : WP.Stable g n) :
    ‖(1 : Lp ℂ 2 (A.model g n X).surface.area →L[ℂ] Lp ℂ 2 (A.model g n X).surface.area) -
        InnerProductSpace.rankOne ℂ (sourceNormalizedConstant A g n X)
          (sourceNormalizedConstant A g n X)‖ ≤ 1 := by
  let c := sourceNormalizedConstant A g n X
  have hC : ‖c‖ = 1 := sourceNormalizedConstant_norm A B g n X hStable
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simp only [sub_apply,one_apply_eq_self,
    InnerProductSpace.rankOne_apply,one_mul]
  let p := inner ℂ c f • c
  change ‖f-p‖ ≤ ‖f‖
  have hp : inner ℂ c (f-p) = 0 := by
    simp only [p,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hC]
    simp
  have hOrth : inner ℂ p (f-p) = 0 := by
    simp only [p,inner_smul_left,hp,mul_zero]
  have hSq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (f-p) hOrth
  rw [show p+(f-p)=f by abel] at hSq
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [pow_two] using (le_add_of_nonneg_left (mul_nonneg (norm_nonneg p) (norm_nonneg p))).trans_eq hSq.symm

end WP.V5.AmbientSpectral
