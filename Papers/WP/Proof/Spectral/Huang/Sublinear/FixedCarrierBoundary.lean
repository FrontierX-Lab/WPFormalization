import Papers.WP.Proof.Spectral.Huang.Nonsimple.ClampedEdgeLengths
import Papers.WP.Proof.Spectral.Huang.Nonsimple.FibreIntegrable

/-! Transfer the cusp-volume sum to the original edge integral. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral

open WP WP.External RetainedProof MeasureTheory Finset Set Real
open scoped _root_.Topology BigOperators

universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}

/-- The full original kernel has the same boundary multiplier as its
deficit-filtered version, with one Jacobian factor per physical edge. -/
theorem actualCarrierKernel_le_cuspWeight {k : ℕ} (p : CarrierPattern k)
    (g n h a : ℕ) (x : Fin k → ℝ) (hk : 1 ≤ k)
    (hs : Stable h (a + k)) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ actualCarrierKernel G p g n h a x ∧
    actualCarrierKernel G p g n h a x ≤
      ((1 + ∑ i, x i) ^ k * exp (∑ i, x i)) *
        ∑ q : ComplementaryAllocation p g n h a, q.labeledWeight G := by
  have hstab : 3 ≤ 2 * h + a + k := by unfold Stable at hs; omega
  unfold actualCarrierKernel
  constructor
  · apply sum_nonneg
    intro q _
    apply mul_nonneg (p.jacobian_nonneg x hx)
    unfold labeledBoundaryWeight wpVolume cuspVolume
    exact div_nonneg (mul_nonneg (by positivity) (mul_nonneg ENNReal.toReal_nonneg
      (prod_nonneg fun _ _ => ENNReal.toReal_nonneg))) ENNReal.toReal_nonneg
  · rw [mul_sum]
    apply sum_le_sum
    intro q _
    calc
      _ ≤ p.jacobian x * (q.labeledWeight G * exp (∑ i, x i)) :=
        mul_le_mul_of_nonneg_left (labeledBoundaryWeight_upper G q x hk hstab hx)
          (p.jacobian_nonneg x hx)
      _ ≤ (1 + ∑ i, x i) ^ k * (q.labeledWeight G * exp (∑ i, x i)) :=
        mul_le_mul_of_nonneg_right (p.jacobian_upper x hx)
          (mul_nonneg (q.labeledWeight_nonneg G) (exp_pos _).le)
      _ = _ := by ring

private theorem actualCarrierKernel_le_on_edgeSupport {k : ℕ} (p : CarrierPattern k)
    (g n h a : ℕ) (hk : 1 ≤ k) (hs : Stable h (a + k))
    (T W : ℝ) (hW : 0 ≤ W)
    (hcusp : (∑ q : ComplementaryAllocation p g n h a, q.labeledWeight G) ≤ W)
    {y : p.Edge → ℝ} (hy : y ∈ edgeSupport p T) :
    0 ≤ actualCarrierKernel G p g n h a (p.slotLengths y) ∧
    actualCarrierKernel G p g n h a (p.slotLengths y) ≤
      (1 + 2 * T) ^ k * exp (2 * T) * W := by
  have hx : ∀ i, 0 ≤ p.slotLengths y i := fun i => (p.slotLengths_positive y hy.1 i).le
  have hΛ : 0 ≤ ∑ i, p.slotLengths y i := sum_nonneg (fun i _ => hx i)
  have hbound := actualCarrierKernel_le_cuspWeight (G := G) p g n h a
    (p.slotLengths y) hk hs hx
  refine ⟨hbound.1, hbound.2.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hcusp (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith [hy.2]) _)
      (exp_le_exp.mpr hy.2) (exp_pos _).le (pow_nonneg (by linarith [hy.2]) _)) hW

/-- Unweighted bounded positive-edge integration of the original Huang
kernel. The explicit edge-box factor is independent of ambient genus and
cusp count. -/
theorem actual_bounded_carrier_kernel_integral {k : ℕ} (p : CarrierPattern k)
    (g n h a : ℕ) (hk : 1 ≤ k) (hs : Stable h (a + k))
    (T W : ℝ) (hT : 0 ≤ T) (hW : 0 ≤ W)
    (hcusp : (∑ q : ComplementaryAllocation p g n h a, q.labeledWeight G) ≤ W) :
    IntegrableOn (fun y => actualCarrierKernel G p g n h a (p.slotLengths y))
      (edgeSupport p T) volume ∧
    0 ≤ ∫ y in edgeSupport p T, actualCarrierKernel G p g n h a (p.slotLengths y) ∧
    (∫ y in edgeSupport p T, actualCarrierKernel G p g n h a (p.slotLengths y)) ≤
      ((1 + 2 * T) ^ k * exp (2 * T) * W) * (2 * T) ^ Fintype.card p.Edge := by
  let f (y : p.Edge → ℝ) := actualCarrierKernel G p g n h a (p.slotLengths y)
  let q (y : p.Edge → ℝ) := actualCarrierKernel G p g n h a (clampedSlots p y)
  let M := (1 + 2 * T) ^ k * exp (2 * T) * W
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hq : Measurable q := actual_carrier_kernel_comp_measurable G p _
    (clampedSlots_continuous p).measurable (clampedSlots_nonneg p) g n h a hs
  have heq : ∀ y ∈ edgeSupport p T, f y = q y := by
    intro y hy
    dsimp [f, q]
    rw [clampedSlots_eq p y hy.1]
  have hpoint : ∀ y ∈ edgeSupport p T, 0 ≤ f y ∧ f y ≤ M :=
    fun _ hy => actualCarrierKernel_le_on_edgeSupport p g n h a hk hs T W hW hcusp hy
  have hmeas := edgeSupport_measurable p T
  have hB := integrable_bounded_edge_box p T M hT ((edgeSupport p T).indicator q)
    (hq.indicator hmeas).aestronglyMeasurable ?_ ?_
  · have hqInt : IntegrableOn q (edgeSupport p T) volume :=
      (integrable_indicator_iff hmeas).mp hB.1
    have hqEq : EqOn f q (edgeSupport p T) := heq
    rw [integral_indicator hmeas, ← setIntegral_congr_fun hmeas hqEq] at hB
    refine ⟨(integrableOn_congr_fun hqEq hmeas).mpr hqInt, ?_, le_abs_self _ |>.trans hB.2⟩
    exact setIntegral_nonneg hmeas (fun y hy => (hpoint y hy).1)
  · intro y
    by_cases hy : y ∈ edgeSupport p T
    · rw [indicator_of_mem hy, ← heq y hy, abs_of_nonneg (hpoint y hy).1]
      exact (hpoint y hy).2
    · simp only [indicator_of_notMem hy, abs_zero]
      exact hM
  · intro y hy
    exact indicator_of_notMem (fun h => hy (edgeSupport_subset_box p T h)) q

abbrev BoundedCarrierOrbitalIntegral
    {H : HyperbolicCurveGeometry.{u,v,w} G} (A : HuangCarrierGeometry G H) : Prop :=
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (g n h a k : ℕ) (_hk : 1 ≤ k) (hs : Stable h (a + k))
      (f : ℝ → ℝ) (T B W : ℝ), HuangTest f T B → 0 ≤ W →
      (∀ p : CarrierPattern k, (∑ q : ComplementaryAllocation p g n h a, q.labeledWeight G) ≤ W) →
      |huangCarrierIntegral G A.bordered g n h a k hs f T| ≤
        ((k.factorial : ℝ)⁻¹ * Fintype.card (CarrierPattern k)) *
          (K * (carrierComplexity h a k : ℝ) * (1 + T) * exp T * B *
            (((1 + 2 * T) ^ k * exp (2 * T)) * W) * (1 + 2 * T) ^ k)

/-- Integrate the original weighted filling fibre over the actual carrier
box, keeping the physical Jacobian and the factor `1/k!`. -/
theorem actual_bounded_carrier_orbital_integral_of_weighted_fibre
    {H : HyperbolicCurveGeometry.{u,v,w} G} (A : HuangCarrierGeometry G H)
    (weighted : ∃ K : ℝ, 1 ≤ K ∧ ∀ (h a k : ℕ) (hs : WP.Stable h (a + k)),
      1 ≤ k → ∀ p : CarrierPattern k, ∀ (f : ℝ → ℝ) (T B M : ℝ),
      HuangTest f T B → 0 ≤ M → ∀ q : (p.Edge → ℝ) → ℝ,
      Measurable q → (∀ y ∈ edgeSupport p T, |q y| ≤ M) →
      Integrable (fun y => edgeFibre A h a k hs p f T y * q y) volume ∧
      |∫ y, edgeFibre A h a k hs p f T y * q y| ≤
        K * (carrierComplexity h a k : ℝ) * (1 + T) * exp T * B * M *
          (2 * T) ^ Fintype.card p.Edge) :
    BoundedCarrierOrbitalIntegral A := by
  obtain ⟨K, hK, hweighted⟩ := weighted
  refine ⟨K, hK, ?_⟩
  intro g n h a k hk hs f T B W hf hW hcusp
  let M := (1 + 2 * T) ^ k * exp (2 * T) * W
  have hT := hf.1
  have hB := hf.2.1
  have hK0 : 0 ≤ K := by linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hEach (p : CarrierPattern k) :
      |∫ y in {y : p.Edge → ℝ | ∀ e, 0 < y e},
        huangCarrierFibre G A.bordered h a k hs (p.slotLengths y) f T *
          actualCarrierKernel G p g n h a (p.slotLengths y)| ≤
        K * (carrierComplexity h a k : ℝ) * (1 + T) * exp T * B * M * (1 + 2 * T) ^ k := by
    let q (y : p.Edge → ℝ) := actualCarrierKernel G p g n h a (clampedSlots p y)
    have hmeas : Measurable q := actual_carrier_kernel_comp_measurable G p _
      (clampedSlots_continuous p).measurable (clampedSlots_nonneg p) g n h a hs
    have hbound : ∀ y ∈ edgeSupport p T, |q y| ≤ M := by
      intro y hy
      dsimp only [q]
      rw [clampedSlots_eq p y hy.1]
      have h := actualCarrierKernel_le_on_edgeSupport p g n h a hk hs T W hW (hcusp p) hy
      rw [abs_of_nonneg h.1]
      exact h.2
    have hI := (hweighted h a k hs hk p f T B M hf hM q hmeas hbound).2
    let F (y : p.Edge → ℝ) := edgeFibre A h a k hs p f T y *
      actualCarrierKernel G p g n h a (p.slotLengths y)
    have hSupport (y : p.Edge → ℝ) (hy : y ∉ {y : p.Edge → ℝ | ∀ e, 0 < y e}) :
        F y = 0 := by
      dsimp only [F]
      rw [edge_fibre_zero_nonpositive A h a k hs p f T y hy, zero_mul]
    change |∫ y in {y : p.Edge → ℝ | ∀ e, 0 < y e}, F y| ≤ _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hSupport]
    unfold F
    rw [fibre_weight_clamp A h a k hs p f T (actualCarrierKernel G p g n h a)]
    refine hI.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc
      _ ≤ (1 + 2 * T) ^ Fintype.card p.Edge :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (actual_edge_card_le p)
  unfold huangCarrierIntegral
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k.factorial : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * ∑ _p : CarrierPattern k,
        K * (carrierComplexity h a k : ℝ) * (1 + T) * exp T * B * M * (1 + 2 * T) ^ k :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => hEach p) (by positivity)
    _ = _ := by simp only [Finset.sum_const, card_univ, nsmul_eq_mul]; ring

/-- Apply the fixed-carrier integral estimate with the original fibre bound. -/
theorem actual_bounded_carrier_orbital_integral
    {H : HyperbolicCurveGeometry.{u,v,w} G} (A : HuangCarrierGeometry G H) :
    BoundedCarrierOrbitalIntegral A :=
  actual_bounded_carrier_orbital_integral_of_weighted_fibre A
    (actual_weighted_fibre_integrable A)

end WP.V5.Spectral
