import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualHolomorphicDominatedIntegral
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualVerticalMatrixFixedPoint

/-! Holomorphy of the SAME actual full matrix BCF fixed point, by its own Banach iterates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveVerticalActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual
open scoped Topology NNReal Matrix.Norms.Elementwise

def verticalHolomorphicDomain (k : ℤ) (x : ℂ) : Set ℂ :=
  {w | verticalRadius k x < w.im}

lemma verticalHolomorphicDomain_isOpen (k : ℤ) (x : ℂ) :
    IsOpen (verticalHolomorphicDomain k x) :=
  isOpen_lt continuous_const Complex.continuous_im

/-- Zero outside the actual domain, only to state ordinary complex differentiability on it. -/
def verticalAmbient (k : ℤ) (x : ℂ) (z : VerticalSpace k x) (w : ℂ) : Mat2 :=
  if hw : verticalRadius k x < w.im then z ⟨w, hw⟩ else 0

@[simp] lemma verticalAmbient_apply {k : ℤ} {x : ℂ} (z : VerticalSpace k x)
    (w : VerticalDomain k x) : verticalAmbient k x z (w : ℂ) = z w := by
  simp only [verticalAmbient, w.property, dite_true]

def verticalAmbientGreenTerm (k : ℤ) (x : ℂ) (z : VerticalSpace k x)
    (w : ℂ) (s : ℝ) : Mat2 :=
  if hw : verticalRadius k x < w.im then verticalGreenTerm k x z ⟨w, hw⟩ s else 0

@[simp] lemma verticalAmbientGreenTerm_apply {k : ℤ} {x : ℂ} (z : VerticalSpace k x)
    (w : VerticalDomain k x) (s : ℝ) :
    verticalAmbientGreenTerm k x z (w : ℂ) s = verticalGreenTerm k x z w s := by
  simp only [verticalAmbientGreenTerm, w.property, dite_true]

/-- Entrywise calculus uses the actual finite sum defining multiplication. No matrix
submultiplicative max-norm instance is introduced. -/
lemma differentiableOn_mat2_mul {U : Set ℂ} {f g : ℂ → Mat2}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (fun w => f w * g w) U := by
  apply differentiableOn_pi.mpr
  intro i
  apply differentiableOn_pi.mpr
  intro j
  simp only [Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun l _ =>
    (differentiableOn_pi.mp (differentiableOn_pi.mp hf i) l).mul
      (differentiableOn_pi.mp (differentiableOn_pi.mp hg l) j)

lemma verticalResidual_differentiableOn (k : ℤ) (x : ℂ) :
    DifferentiableOn ℂ (pulledPhaseResidual k x) (verticalHolomorphicDomain k x) := by
  intro w hw
  let v : VerticalDomain k x := ⟨w, hw⟩
  have h := pulledPhaseResidual_analytic_slit
    (Or.inr (vertical_domain_im v).ne') (vertical_domain_size v)
  exact h.differentiableAt.differentiableWithinAt

lemma verticalHolomorphicDomain_shift {k : ℤ} {x : ℂ} {w : ℂ}
    (hw : w ∈ verticalHolomorphicDomain k x) {s : ℝ} (hs : 0 ≤ s) :
    w + (s : ℂ) * I ∈ verticalHolomorphicDomain k x := by
  change verticalRadius k x < (w + (s : ℂ) * I).im
  simpa using lt_add_of_lt_of_nonneg hw hs

lemma verticalAmbientGreenTerm_eq {k : ℤ} {x : ℂ} (z : VerticalSpace k x)
    {w : ℂ} (hw : w ∈ verticalHolomorphicDomain k x) {s : ℝ} (hs : 0 ≤ s) :
    verticalAmbientGreenTerm k x z w s = verticalConjugate s
      (pulledPhaseResidual k x (w + (s : ℂ) * I) *
        verticalAmbient k x z (w + (s : ℂ) * I)) := by
  let v : VerticalDomain k x := ⟨w, hw⟩
  change verticalAmbientGreenTerm k x z (v : ℂ) s = _
  rw [verticalAmbientGreenTerm_apply, verticalGreenTerm]
  rw [← verticalAmbient_apply z (verticalShift k x v s), verticalShift_eq v hs]

lemma verticalAmbientGreenTerm_differentiableOn {k : ℤ} {x : ℂ} (z : VerticalSpace k x)
    (hz : DifferentiableOn ℂ (verticalAmbient k x z) (verticalHolomorphicDomain k x))
    {s : ℝ} (hs : 0 ≤ s) :
    DifferentiableOn ℂ (fun w => verticalAmbientGreenTerm k x z w s)
      (verticalHolomorphicDomain k x) := by
  have hshift : DifferentiableOn ℂ (fun w : ℂ => w + (s : ℂ) * I)
      (verticalHolomorphicDomain k x) := differentiableOn_id.add_const _
  have hmaps : MapsTo (fun w : ℂ => w + (s : ℂ) * I)
      (verticalHolomorphicDomain k x) (verticalHolomorphicDomain k x) :=
    fun _ hw => verticalHolomorphicDomain_shift hw hs
  have hR := (verticalResidual_differentiableOn k x).comp hshift hmaps
  have hZ := hz.comp hshift hmaps
  have hp := differentiableOn_mat2_mul
    (differentiableOn_mat2_mul (differentiableOn_const (c := verticalLeft s))
      (differentiableOn_mat2_mul hR hZ))
    (differentiableOn_const (c := verticalRight s))
  apply hp.congr
  intro w hw
  exact verticalAmbientGreenTerm_eq z hw hs

lemma verticalAmbientGreenTerm_aestronglyMeasurable (k : ℤ) (x : ℂ)
    (z : VerticalSpace k x) (w : ℂ) :
    AEStronglyMeasurable (verticalAmbientGreenTerm k x z w) (volume.restrict (Ioi 0)) := by
  unfold verticalAmbientGreenTerm
  split_ifs with hw
  · exact ((verticalGreenTerm_continuous k x z).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact aestronglyMeasurable_const

/-- The true operator preserves holomorphy by its own global integrable bound. -/
theorem verticalVolterraOperator_holomorphic {k : ℤ} {x : ℂ} (z : VerticalSpace k x)
    (hz : DifferentiableOn ℂ (verticalAmbient k x z) (verticalHolomorphicDomain k x)) :
    DifferentiableOn ℂ (verticalAmbient k x (verticalVolterraOperator k x z))
      (verticalHolomorphicDomain k x) := by
  have hhol : ∀ᵐ s : ℝ ∂(volume.restrict (Ioi 0)),
      DifferentiableOn ℂ (fun w => verticalAmbientGreenTerm k x z w s)
        (verticalHolomorphicDomain k x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact verticalAmbientGreenTerm_differentiableOn z hz hs.le
  have hbound : ∀ᵐ s : ℝ ∂(volume.restrict (Ioi 0)),
      ∀ w ∈ verticalHolomorphicDomain k x, ‖verticalAmbientGreenTerm k x z w s‖ ≤
        (2 * phaseResidualBound k x * ‖z‖) * (s + verticalRadius k x) ^ (-6 / 5 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs w hw
    change verticalRadius k x < w.im at hw
    simpa only [verticalAmbientGreenTerm, hw, dite_true] using
      verticalGreenTerm_uniform_bound z (⟨w, hw⟩ : VerticalDomain k x) hs.le
  have hint : IntegrableOn (fun s : ℝ => (2 * phaseResidualBound k x * ‖z‖) *
      (s + verticalRadius k x) ^ (-6 / 5 : ℝ)) (Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (a := (-6 / 5 : ℝ))
      (m := verticalRadius k x) (by norm_num)
      (by linarith [(verticalRadius_bounds k x).1] : -verticalRadius k x < 0)).const_mul _
  have hIntegral := differentiableOn_integral_of_holomorphic_dominated
    (verticalHolomorphicDomain_isOpen k x)
    (verticalAmbientGreenTerm_aestronglyMeasurable k x z) hhol hbound hint
  have hc : DifferentiableOn ℂ (fun _ : ℂ => (1 : Mat2))
      (verticalHolomorphicDomain k x) := differentiableOn_const _
  apply (hc.sub (hIntegral.fun_const_smul I)).congr
  intro w hw
  change verticalRadius k x < w.im at hw
  simp only [verticalAmbient, hw, dite_true]
  change verticalVolterraValue k x z ⟨w, hw⟩ = _
  simp only [verticalVolterraValue, verticalGreenIntegral]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _hs
  exact (verticalAmbientGreenTerm_apply z ⟨w, hw⟩ s).symm

def actualVerticalIterate (k : ℤ) (x : ℂ) (n : ℕ) : VerticalSpace k x :=
  (verticalVolterraOperator k x)^[n] (BoundedContinuousFunction.const _ (1 : Mat2))

lemma actualVerticalIterate_holomorphic (k : ℤ) (x : ℂ) (n : ℕ) :
    DifferentiableOn ℂ (verticalAmbient k x (actualVerticalIterate k x n))
      (verticalHolomorphicDomain k x) := by
  induction n with
  | zero =>
    apply (differentiableOn_const (c := (1 : Mat2))).congr
    intro w hw
    change verticalRadius k x < w.im at hw
    simp only [actualVerticalIterate, Function.iterate_zero, id_eq,
      verticalAmbient, hw, dite_true, BoundedContinuousFunction.const_apply]
  | succ n ih =>
    simpa only [actualVerticalIterate, Function.iterate_succ_apply'] using
      verticalVolterraOperator_holomorphic (actualVerticalIterate k x n) ih

lemma actualVerticalIterate_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (actualVerticalIterate k x) atTop (𝓝 (actualVerticalMatrix k x)) :=
  (verticalVolterraOperator_contracting k x).tendsto_iterate_fixedPoint _

lemma actualVerticalIterate_tendstoUniformlyOn (k : ℤ) (x : ℂ) :
    TendstoUniformlyOn (fun n => verticalAmbient k x (actualVerticalIterate k x n))
      (verticalAmbient k x (actualVerticalMatrix k x)) atTop
      (verticalHolomorphicDomain k x) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (actualVerticalIterate_tendsto k x) ε hε]
    with n hn w hw
  let v : VerticalDomain k x := ⟨w, hw⟩
  change dist (verticalAmbient k x (actualVerticalMatrix k x) (v : ℂ))
    (verticalAmbient k x (actualVerticalIterate k x n) (v : ℂ)) < ε
  rw [verticalAmbient_apply, verticalAmbient_apply, dist_comm]
  exact (BoundedContinuousFunction.dist_coe_le_dist v).trans_lt hn

/-- This is the original parent Banach fixed point, now proved holomorphic on ALL Omega. -/
theorem actualVerticalMatrix_holomorphic (k : ℤ) (x : ℂ) :
    DifferentiableOn ℂ (verticalAmbient k x (actualVerticalMatrix k x))
      (verticalHolomorphicDomain k x) :=
  (actualVerticalIterate_tendstoUniformlyOn k x).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (actualVerticalIterate_holomorphic k x))
    (verticalHolomorphicDomain_isOpen k x)

end WP.Analysis.PainleveVerticalActual
