import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ClampedReducedResolvent

/-! Joint physical matrix coefficients for the common pole-removed
spectral weight, using the literal real continuous calculi of each fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped CStarAlgebra InnerProductSpace NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.ModelZeta

abbrev RightSpectralParameter := rightHalfPlane (1 / 2)

abbrev SmallSpectralValue := Ico (0 : ℝ) (1 / 4)

set_option maxHeartbeats 1200000 in
-- The compact-open proof expands the two dependent spectral-interval projections.
/-- The common scalar weight of the original reduced resolvent. -/
def clampedReducedWeight (v : SmallSpectralValue) (z : RightSpectralParameter) : C(ℝ, ℂ) :=
  ⟨fun x => (x : ℂ) * clampedReducedFactor v.val z.val x, by
    have hInput : Continuous (fun x : ℝ => ((v, z), x)) :=
      continuous_const.prodMk continuous_id
    have hFactor : Continuous (fun x : ℝ => clampedReducedFactor v.val z.val x) :=
      clampedReducedFactor_joint_continuous.comp hInput
    exact Complex.continuous_ofReal.mul hFactor⟩

private theorem clampedReducedWeight_eval_continuous :
    Continuous (fun p : (SmallSpectralValue × RightSpectralParameter) × ℝ =>
      clampedReducedWeight p.1.1 p.1.2 p.2) :=
  (Complex.continuous_ofReal.comp continuous_snd).mul clampedReducedFactor_joint_continuous

private def clampedReducedReal (p : SmallSpectralValue × RightSpectralParameter) : C(ℝ, ℝ) :=
  ⟨fun x => (clampedReducedWeight p.1 p.2 x).re,
    Complex.continuous_re.comp (clampedReducedWeight p.1 p.2).continuous⟩

private def clampedReducedImag (p : SmallSpectralValue × RightSpectralParameter) : C(ℝ, ℝ) :=
  ⟨fun x => (clampedReducedWeight p.1 p.2 x).im,
    Complex.continuous_im.comp (clampedReducedWeight p.1 p.2).continuous⟩

private theorem clampedReducedWeight_on_interval_continuous :
    Continuous (fun p : (SmallSpectralValue × RightSpectralParameter) × InverseSpectrumInterval =>
      clampedReducedWeight p.1.1 p.1.2 p.2.val) := by
  let X := (SmallSpectralValue × RightSpectralParameter) × InverseSpectrumInterval
  let Y := (SmallSpectralValue × RightSpectralParameter) × ℝ
  let f : X → Y := fun p => (p.1, p.2.val)
  let g : Y → ℂ := fun p => clampedReducedWeight p.1.1 p.1.2 p.2
  have hf : Continuous f := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hg : Continuous g := clampedReducedWeight_eval_continuous
  change Continuous (g ∘ f)
  exact hg.comp hf

private theorem clampedReducedReal_restrict_continuous :
    Continuous (fun p => (clampedReducedReal p).restrict InverseSpectrumInterval) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact Complex.continuous_re.comp clampedReducedWeight_on_interval_continuous

private theorem clampedReducedImag_restrict_continuous :
    Continuous (fun p => (clampedReducedImag p).restrict InverseSpectrumInterval) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact Complex.continuous_im.comp clampedReducedWeight_on_interval_continuous

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private theorem shiftedInverse_matrix_apply_restrict
    (R : V →L[ℂ] V) (hR : IsSelfAdjoint R) (hrange : spectrum ℝ R ⊆ InverseSpectrumInterval)
    (u v : V) (f : C(ℝ, ℝ)) :
    shiftedInverseMatrixFunctional R hR hrange u v (f.restrict InverseSpectrumInterval) =
      inner ℂ u (cfc (p := IsSelfAdjoint) f R v) := by
  rw [cfc_apply _ R hR f.continuous.continuousOn]
  rfl

private theorem cfc_complex_read_real_imag (R : V →L[ℂ] V) (hR : IsSelfAdjoint R)
    (f : C(ℝ, ℂ)) :
    cfc (fun x : ℂ => f x.re) R =
      cfc (fun x : ℝ => (f x).re) R + Complex.I • cfc (fun x : ℝ => (f x).im) R := by
  have hRe : Continuous (fun x : ℂ => (((f x.re).re : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp (f.continuous.comp Complex.continuous_re))
  have hIm : Continuous (fun x : ℂ => (((f x.re).im : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Complex.continuous_im.comp (f.continuous.comp Complex.continuous_re))
  have hF : (fun x : ℂ => f x.re) = fun x : ℂ =>
      ((f x.re).re : ℂ) + Complex.I * ((f x.re).im : ℂ) := by
    funext x
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  rw [hF, cfc_add R _ _ hRe.continuousOn (hIm.const_mul _).continuousOn,
    cfc_const_mul _ _ R hIm.continuousOn,
    ← cfc_real_eq_complex (fun x : ℝ => (f x).re) hR,
    ← cfc_real_eq_complex (fun x : ℝ => (f x).im) hR]

set_option maxHeartbeats 1600000 in
-- The evaluation has fibre-dependent Hilbert and scalar-calculus instances.
/-- A family with continuous scalar negative-resolvent tests has continuous
coefficients of the true clamped branch on the full original half-plane. -/
theorem continuous_clampedReducedResolvent_matrix
    {T : Type*} [TopologicalSpace T] (E : T → Type*)
    [∀ t, NormedAddCommGroup (E t)] [∀ t, InnerProductSpace ℂ (E t)] [∀ t, CompleteSpace (E t)]
    (R : ∀ t, E t →L[ℂ] E t) (hR : ∀ t, IsSelfAdjoint (R t))
    (hRange : ∀ t, spectrum ℝ (R t) ⊆ InverseSpectrumInterval)
    (u v : ∀ t, E t) (energy : T → SmallSpectralValue) (hEnergy : Continuous energy)
    (hCalc : Continuous (fun p : T × C(InverseSpectrumInterval, ℝ) =>
      shiftedInverseMatrixFunctional (R p.1) (hR p.1) (hRange p.1) (u p.1) (v p.1) p.2)) :
    Continuous (fun p : T × RightSpectralParameter =>
      inner ℂ (u p.1) (cfc (fun x : ℂ => clampedReducedWeight (energy p.1) p.2 x.re)
        (R p.1) (v p.1))) := by
  let D := T × RightSpectralParameter
  let q (p : D) : SmallSpectralValue × RightSpectralParameter := (energy p.1, p.2)
  have hQ : Continuous q := (hEnergy.comp continuous_fst).prodMk continuous_snd
  let re (p : D) := (clampedReducedReal (q p)).restrict InverseSpectrumInterval
  let im (p : D) := (clampedReducedImag (q p)).restrict InverseSpectrumInterval
  have hRe : Continuous re := clampedReducedReal_restrict_continuous.comp hQ
  have hIm : Continuous im := clampedReducedImag_restrict_continuous.comp hQ
  let L (t : T) := shiftedInverseMatrixFunctional (R t) (hR t) (hRange t) (u t) (v t)
  have hReValue : Continuous (fun p : D => L p.1 (re p)) :=
    hCalc.comp (continuous_fst.prodMk hRe)
  have hImValue : Continuous (fun p : D => L p.1 (im p)) :=
    hCalc.comp (continuous_fst.prodMk hIm)
  let g (p : D) := L p.1 (re p) + Complex.I * L p.1 (im p)
  have hg : Continuous g := hReValue.add (hImValue.const_mul Complex.I)
  have hEq (p : D) :
      inner ℂ (u p.1) (cfc (fun x : ℂ => clampedReducedWeight (energy p.1) p.2 x.re)
        (R p.1) (v p.1)) = g p := by
    rw [cfc_complex_read_real_imag _ (hR p.1), add_apply, smul_apply, inner_add_right,
      inner_smul_right]
    change _ = shiftedInverseMatrixFunctional _ _ _ _ _
        ((clampedReducedReal (q p)).restrict InverseSpectrumInterval) +
      Complex.I * shiftedInverseMatrixFunctional _ _ _ _ _
        ((clampedReducedImag (q p)).restrict InverseSpectrumInterval)
    rw [shiftedInverse_matrix_apply_restrict, shiftedInverse_matrix_apply_restrict]
    rfl
  rwa [show (fun p : D => inner ℂ (u p.1)
    (cfc (fun x : ℂ => clampedReducedWeight (energy p.1) p.2 x.re) (R p.1) (v p.1))) = g from
      funext hEq]

/-- The common clamped weight multiplied by a power of the fixed negative
shift. The second moment is the two-sided compact trace regularization. -/
def weightedClampedReducedWeight (n : ℕ) (a : SmallSpectralValue)
    (z : RightSpectralParameter) : C(ℝ, ℂ) :=
  ⟨fun x => (x : ℂ) ^ n * clampedReducedWeight a z x,
    (Complex.continuous_ofReal.pow n).mul (clampedReducedWeight a z).continuous⟩

set_option maxHeartbeats 1600000 in
-- The calculation evaluates the same scalar tests on each original Hilbert fibre.
/-- The weighted complex calculus retains continuity of the original scalar
matrix coefficients, including the two factors of the fixed inverse at −1. -/
theorem continuous_weightedClampedReducedResolvent_matrix
    {T : Type*} [TopologicalSpace T] (E : T → Type*)
    [∀ t, NormedAddCommGroup (E t)] [∀ t, InnerProductSpace ℂ (E t)] [∀ t, CompleteSpace (E t)]
    (R : ∀ t, E t →L[ℂ] E t) (hR : ∀ t, IsSelfAdjoint (R t))
    (hRange : ∀ t, spectrum ℝ (R t) ⊆ InverseSpectrumInterval)
    (u v : ∀ t, E t) (energy : T → SmallSpectralValue) (hEnergy : Continuous energy)
    (hCalc : Continuous (fun p : T × C(InverseSpectrumInterval, ℝ) =>
      shiftedInverseMatrixFunctional (R p.1) (hR p.1) (hRange p.1) (u p.1) (v p.1) p.2))
    (n : ℕ) :
    Continuous (fun p : T × RightSpectralParameter =>
      inner ℂ (u p.1) (cfc (fun x : ℂ => weightedClampedReducedWeight n (energy p.1) p.2 x.re)
        (R p.1) (v p.1))) := by
  let D := T × RightSpectralParameter
  let q (p : D) : SmallSpectralValue × RightSpectralParameter := (energy p.1, p.2)
  let power : C(ℝ, ℝ) := ⟨fun x => x ^ n, continuous_id.pow n⟩
  let re (p : D) := (power * clampedReducedReal (q p)).restrict InverseSpectrumInterval
  let im (p : D) := (power * clampedReducedImag (q p)).restrict InverseSpectrumInterval
  let L (t : T) := shiftedInverseMatrixFunctional (R t) (hR t) (hRange t) (u t) (v t)
  have hQ : Continuous q := (hEnergy.comp continuous_fst).prodMk continuous_snd
  have hRe : Continuous re :=
    (continuous_const (y := power.restrict InverseSpectrumInterval)).mul
      (clampedReducedReal_restrict_continuous.comp hQ)
  have hIm : Continuous im :=
    (continuous_const (y := power.restrict InverseSpectrumInterval)).mul
      (clampedReducedImag_restrict_continuous.comp hQ)
  have hReValue : Continuous (fun p : D => L p.1 (re p)) :=
    hCalc.comp (continuous_fst.prodMk hRe)
  have hImValue : Continuous (fun p : D => L p.1 (im p)) :=
    hCalc.comp (continuous_fst.prodMk hIm)
  let g (p : D) := L p.1 (re p) + Complex.I * L p.1 (im p)
  have hg : Continuous g := hReValue.add (hImValue.const_mul Complex.I)
  have hEq (p : D) :
      inner ℂ (u p.1) (cfc (fun x : ℂ => weightedClampedReducedWeight n (energy p.1) p.2 x.re)
        (R p.1) (v p.1)) = g p := by
    rw [cfc_complex_read_real_imag _ (hR p.1), add_apply, smul_apply, inner_add_right,
      inner_smul_right]
    change _ = shiftedInverseMatrixFunctional _ _ _ _ _
        ((power * clampedReducedReal (q p)).restrict InverseSpectrumInterval) +
      Complex.I * shiftedInverseMatrixFunctional _ _ _ _ _
        ((power * clampedReducedImag (q p)).restrict InverseSpectrumInterval)
    rw [shiftedInverse_matrix_apply_restrict, shiftedInverse_matrix_apply_restrict]
    have hReal : (fun x : ℝ => (weightedClampedReducedWeight n (energy p.1) p.2 x).re) =
        (power * clampedReducedReal (q p) : C(ℝ, ℝ)) := by
      funext x
      change ((x : ℂ) ^ n * clampedReducedWeight (energy p.1) p.2 x).re =
        x ^ n * (clampedReducedWeight (energy p.1) p.2 x).re
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
    have hImag : (fun x : ℝ => (weightedClampedReducedWeight n (energy p.1) p.2 x).im) =
        (power * clampedReducedImag (q p) : C(ℝ, ℝ)) := by
      funext x
      change ((x : ℂ) ^ n * clampedReducedWeight (energy p.1) p.2 x).im =
        x ^ n * (clampedReducedWeight (energy p.1) p.2 x).im
      rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero]
    rw [hReal, hImag]
  rwa [show (fun p : D => inner ℂ (u p.1)
    (cfc (fun x : ℂ => weightedClampedReducedWeight n (energy p.1) p.2 x.re) (R p.1) (v p.1))) =
    g from funext hEq]


end WP.V5.Spectral.SchulzeExact
