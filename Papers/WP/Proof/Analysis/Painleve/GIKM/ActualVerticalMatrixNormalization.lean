import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualVerticalEntireMatrix

/-! True determinant normalization and leading asymptotics of the SAME entire matrix frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveVerticalActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma verticalPhase_norm_lower {k : ℤ} {x : ℂ} (w : VerticalDomain k x) :
    ‖(w : ℂ)‖ ^ (2 / 5 : ℝ) / 4 ≤ ‖actualPhaseInverse x w‖ := by
  have hb := actualPhaseInverse_norm_bounds
    (phaseInverse_annular_ready (vertical_domain_size w)).1
  rw [phaseScale_norm_power (w : ℂ) 2] at hb
  have hp : ‖(w : ℂ)‖ ^ (2 / 5 : ℝ) ≤
      (5 / 4 * ‖(w : ℂ)‖) ^ (2 / 5 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) (by nlinarith [norm_nonneg (w : ℂ)]) (by norm_num)
  linarith [hb.1]

lemma verticalPhase_norm_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (fun w : VerticalDomain k x => ‖actualPhaseInverse x w‖)
      (comap (fun w : VerticalDomain k x => ‖(w : ℂ)‖) atTop) atTop := by
  have hn : Tendsto (fun w : VerticalDomain k x => ‖(w : ℂ)‖)
      (comap (fun w : VerticalDomain k x => ‖(w : ℂ)‖) atTop) atTop := tendsto_comap
  have hp0 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp hn
  have hp := hp0.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  exact tendsto_atTop_mono (fun w => verticalPhase_norm_lower w) hp

lemma verticalPhase_root_norm_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (fun w : VerticalDomain k x => ‖branchRoot (actualPhaseInverse x w)‖)
      (comap (fun w : VerticalDomain k x => ‖(w : ℂ)‖) atTop) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [(verticalPhase_norm_tendsto k x).eventually
    (eventually_ge_atTop ((max b 0 + 1) ^ 2))] with w hw
  have he := branchRoot_norm_sq (actualPhaseInverse x w)
  have hpos : 0 < max b 0 + 1 := by linarith [le_max_right b 0]
  nlinarith [norm_nonneg (branchRoot (actualPhaseInverse x w)), le_max_left b 0]

/-- The actual finite-Laurent F5 tends to I along the SAME nonempty whole-domain filter. -/
lemma verticalPhase_F5_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (fun w : VerticalDomain k x => infinityF5 k x (actualPhaseInverse x w))
      (comap (fun w : VerticalDomain k x => ‖(w : ℂ)‖) atTop) (𝓝 (1 : Mat2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    ((verticalPhase_root_norm_tendsto k x).const_div_atTop (infinityFBound k x))
  apply Eventually.of_forall
  intro w
  exact infinityF5_sub_one_bound
    (infinityTail_large (phaseInverse_annular_ready (vertical_domain_size w)).2.1).1

/-- Exact -1 is obtained from the actual F5 and W limits, not assumed for either factor. -/
theorem actualVerticalCoefficient_det (k : ℤ) (x : ℂ) :
    Matrix.det (actualVerticalCoefficient k x) = -1 := by
  let f : Filter (VerticalDomain k x) :=
    comap (fun w : VerticalDomain k x => ‖(w : ℂ)‖) atTop
  have : NeBot f := vertical_norm_filter_neBot k x
  have hdet : Continuous (fun M : Mat2 => Matrix.det M) := continuous_id.matrix_det
  have hF : Tendsto (fun w : VerticalDomain k x =>
      Matrix.det (infinityF5 k x (actualPhaseInverse x w))) f (𝓝 1) := by
    simpa only [f, Function.comp_def, Matrix.det_one] using
      hdet.continuousAt.tendsto.comp (verticalPhase_F5_tendsto k x)
  have hW : Tendsto (fun w : VerticalDomain k x => Matrix.det (actualVerticalMatrix k x w))
      f (𝓝 1) := by
    simpa only [f, Function.comp_def, Matrix.det_one] using
      hdet.continuousAt.tendsto.comp (actualVerticalMatrix_tendsto k x)
  have hlimit : Tendsto (fun _w : VerticalDomain k x =>
      Matrix.det (actualVerticalCoefficient k x)) f (𝓝 (-1 : ℂ)) := by
    have ht := hF.neg.mul hW
    have heq : (fun w : VerticalDomain k x =>
        -Matrix.det (infinityF5 k x (actualPhaseInverse x w)) *
          Matrix.det (actualVerticalMatrix k x w)) =ᶠ[f]
        (fun _w : VerticalDomain k x => Matrix.det (actualVerticalCoefficient k x)) :=
      Eventually.of_forall fun w => (actualVerticalCoefficient_det_formula k x w).symm
    simpa only [neg_mul, one_mul] using ht.congr' heq
  have hconstant : Tendsto (fun _w : VerticalDomain k x =>
      Matrix.det (actualVerticalCoefficient k x)) f
      (𝓝 (Matrix.det (actualVerticalCoefficient k x))) := tendsto_const_nhds
  exact tendsto_nhds_unique hconstant hlimit

theorem actualEntireMatrix_det (k : ℤ) (x lam : ℂ) :
    Matrix.det (actualEntireMatrix k x lam) = -1 := by
  rw [actualEntireMatrix_det_factor, actualVerticalCoefficient_det]

def actualEntireMatrixInverse (k : ℤ) (x lam : ℂ) : Mat2 :=
  -Matrix.adjugate (actualEntireMatrix k x lam)

lemma actualEntireMatrix_inverse (k : ℤ) (x lam : ℂ) :
    actualEntireMatrixInverse k x lam * actualEntireMatrix k x lam = 1 ∧
      actualEntireMatrix k x lam * actualEntireMatrixInverse k x lam = 1 := by
  constructor
  · simp [actualEntireMatrixInverse, neg_mul, Matrix.adjugate_mul, actualEntireMatrix_det]
  · simp [actualEntireMatrixInverse, mul_neg, Matrix.mul_adjugate, actualEntireMatrix_det]

def normalizedEntireMatrix (k : ℤ) (x : ℂ) (w : VerticalDomain k x) : Mat2 :=
  infinityF5Inv k x (actualPhaseInverse x w) * branchGaugeInv (actualPhaseInverse x w) *
    actualEntireMatrix k x (actualPhaseInverse x w) * phaseDiagonal (-(w : ℂ))

/-- The actual entire matrix has EXACTLY the original whole-domain Volterra normalization. -/
lemma normalizedEntireMatrix_eq (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    normalizedEntireMatrix k x w = actualVerticalMatrix k x w := by
  have hInv : (infinityF5Inv k x (actualPhaseInverse x w) *
      branchGaugeInv (actualPhaseInverse x w)) * actualGF k x (actualPhaseInverse x w) = 1 := by
    unfold actualGF
    rw [mul_assoc, ← mul_assoc (branchGaugeInv (actualPhaseInverse x w)),
      (branchGauge_inverse (slitPlane_ne_zero (verticalPhase_slit w))).1, one_mul,
      (infinityF5Inv_inverse (verticalPhase_F5_det_ne_zero w)).1]
  rw [normalizedEntireMatrix, actualEntireMatrix_matches, actualPhaseMatrix, verticalAmbient_apply]
  calc
    _ = ((infinityF5Inv k x (actualPhaseInverse x w) *
        branchGaugeInv (actualPhaseInverse x w)) * actualGF k x (actualPhaseInverse x w)) *
        actualVerticalMatrix k x w * (phaseDiagonal w * phaseDiagonal (-(w : ℂ))) := by
      noncomm_ring
    _ = _ := by rw [hInv, (phaseDiagonal_inverse w).1, one_mul, mul_one]

lemma normalizedEntireMatrix_tail_bound (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    ‖normalizedEntireMatrix k x w - 1‖ ≤ 24 * phaseResidualBound k x *
      ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) := by
  rw [normalizedEntireMatrix_eq]
  exact actualVerticalMatrix_tail_bound k x w

lemma normalizedEntireMatrix_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (normalizedEntireMatrix k x)
      (comap (fun w : VerticalDomain k x => ‖(w : ℂ)‖) atTop) (𝓝 (1 : Mat2)) := by
  have heq : normalizedEntireMatrix k x = fun w => actualVerticalMatrix k x w :=
    funext (normalizedEntireMatrix_eq k x)
  rw [heq]
  exact actualVerticalMatrix_tendsto k x

/-- Actual normal parameters only: an entire, everywhere invertible SAME-A full matrix frame,
matched on ALL Omega and carrying the SAME genuine leading whole-matrix normalization. -/
theorem exists_actual_entire_vertical_matrix_frame (k : ℤ) {x : ℂ}
    (_hx : x ∈ actualKapaevRegularSet k) :
    ∃ Y : ℂ → Mat2, AnalyticOnNhd ℂ Y univ ∧
      (∀ lam : ℂ, HasDerivAt Y (actualLaxA k lam x * Y lam) lam) ∧
      (∀ lam : ℂ, Matrix.det (Y lam) = -1) ∧
      (∃ V : ℂ → Mat2, ∀ lam, V lam * Y lam = 1 ∧ Y lam * V lam = 1) ∧
      (∀ w : VerticalDomain k x, Y (actualPhaseInverse x w) =
        branchGauge (actualPhaseInverse x w) * infinityF5 k x (actualPhaseInverse x w) *
          actualVerticalMatrix k x w * phaseDiagonal w) ∧
      (∀ w : VerticalDomain k x,
        infinityF5Inv k x (actualPhaseInverse x w) * branchGaugeInv (actualPhaseInverse x w) *
          Y (actualPhaseInverse x w) * phaseDiagonal (-(w : ℂ)) = actualVerticalMatrix k x w) ∧
      (∀ w : VerticalDomain k x, ‖infinityF5Inv k x (actualPhaseInverse x w) *
        branchGaugeInv (actualPhaseInverse x w) * Y (actualPhaseInverse x w) *
          phaseDiagonal (-(w : ℂ)) - 1‖ ≤
            24 * phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ)) ∧
      Tendsto (fun w : VerticalDomain k x => infinityF5Inv k x (actualPhaseInverse x w) *
        branchGaugeInv (actualPhaseInverse x w) * Y (actualPhaseInverse x w) *
          phaseDiagonal (-(w : ℂ)))
        (comap (fun w : VerticalDomain k x => ‖(w : ℂ)‖) atTop) (𝓝 (1 : Mat2)) := by
  refine ⟨actualEntireMatrix k x, actualEntireMatrix_entire k x,
    actualEntireMatrix_hasDerivAt k x, actualEntireMatrix_det k x,
    ⟨actualEntireMatrixInverse k x, actualEntireMatrix_inverse k x⟩, ?_,
    normalizedEntireMatrix_eq k x, normalizedEntireMatrix_tail_bound k x,
    normalizedEntireMatrix_tendsto k x⟩
  intro w
  simpa only [actualPhaseMatrix, actualGF, verticalAmbient_apply] using
    actualEntireMatrix_matches k x w

end WP.Analysis.PainleveVerticalActual
