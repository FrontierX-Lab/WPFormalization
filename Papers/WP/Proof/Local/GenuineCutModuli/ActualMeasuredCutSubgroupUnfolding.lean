import Papers.WP.Proof.Local.GenuineCutModuli.MeasuredGroupOrbitUnfolding

/-! Unfold an arbitrary stabilizer of a marked configuration. The index
can be infinite. The argument only uses the original parent atlas and a
normalized weight, with no choice of quotient measure for the stabilizer. -/

noncomputable section
set_option autoImplicit false

open Function MeasureTheory
open scoped ENNReal

namespace WP.V5.BoundaryRelabelProposal

variable {K X Q : Type*} [Group K] [Countable K] [MulAction K X]
  [MeasurableSpace X] [MeasurableSpace Q]

omit [Countable K] in
private def subgroupOrbitEnumeration (H : Subgroup K) : (K ⧸ H) × H ≃ K :=
  Equiv.ofBijective (fun p : (K ⧸ H) × H => (p.2 : K) * p.1.out⁻¹) (by
    have hClass (c : K ⧸ H) (h : H) :
        QuotientGroup.mk (s := H) (((h : K) * c.out⁻¹)⁻¹) = c := by
      refine Eq.trans ?_ (Quotient.out_eq c)
      apply QuotientGroup.eq.mpr
      simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one] using h.property
    constructor
    · rintro ⟨c, h⟩ ⟨d, k⟩ he
      obtain rfl : c = d := (hClass c h).symm.trans
        ((congrArg (fun g : K => QuotientGroup.mk (s := H) g⁻¹) he).trans (hClass d k))
      exact congrArg (c, ·) (Subtype.ext (mul_right_cancel he))
    · intro g
      let c : K ⧸ H := QuotientGroup.mk g⁻¹
      have h : g * c.out ∈ H := by
        have hc : QuotientGroup.mk (s := H) g⁻¹ = QuotientGroup.mk c.out :=
          (Quotient.out_eq c).symm
        simpa only [inv_inv] using QuotientGroup.eq.mp hc
      exact ⟨(c, ⟨_, h⟩), mul_inv_cancel_right g c.out⟩)

variable (μ : Measure X) (ν : Measure Q) (π : X → Q) (σ : Q → X)
  (hπ : Measurable π) (hσ : Measurable σ) (hr : RightInverse σ π)
  (ho : ∀ x y, π x = π y ↔ ∃ k : K, k • x = y)
  (hp : ∀ k : K, MeasurePreserving (fun x : X => k • x) μ μ)
  (C : MeasuredOrbitCharts K μ π ν) (H : Subgroup K)

include hπ hσ hr ho hp C in
/-- Decompose an arbitrary marked integral by cosets of a stabilizer,
then sum over the stabilizer itself. The pointwise order of the two
sums is justified by nonnegativity. -/
theorem measuredOrbitCharts_lintegral_subgroup
    (w : X → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ x, w x ∂μ) = ∫⁻ q, ∑' c : K ⧸ H, ∑' h : H,
        w (h • (c.out⁻¹ • σ q)) ∂ν := by
  rw [← measuredOrbitCharts_lintegral_group_sum μ ν π σ hπ hσ hr ho hp C w hw]
  refine lintegral_congr fun q => ?_
  rw [← (subgroupOrbitEnumeration H).tsum_eq (fun k : K => w (k • σ q)), ENNReal.tsum_prod']
  refine tsum_congr fun c => tsum_congr fun h => ?_
  change w (((h : K) * c.out⁻¹) • σ q) = w ((h : K) • (c.out⁻¹ • σ q))
  rw [mul_smul]

include hπ hσ hr ho hp C in
/-- A test on one marked cut orbit unfolds directly to the marked
space. The weight may depend on twists and all child markings together. -/
theorem measuredOrbitCharts_lintegral_coset_weight
    (f w : X → ℝ≥0∞) (hf : Measurable f) (hw : Measurable w)
    (hfH : ∀ (h : H) x, f (h • x) = f x)
    (hwH : ∀ x, (∑' h : H, w (h • x)) = 1) :
    (∫⁻ q, ∑' c : K ⧸ H, f (c.out⁻¹ • σ q) ∂ν) = ∫⁻ x, f x * w x ∂μ := by
  change _ = ∫⁻ x, (f * w) x ∂μ
  rw [measuredOrbitCharts_lintegral_subgroup μ ν π σ hπ hσ hr ho hp C H _ (hf.mul hw)]
  refine lintegral_congr fun q => tsum_congr fun c => ?_
  change f (c.out⁻¹ • σ q) =
    ∑' h : H, f (h • (c.out⁻¹ • σ q)) * w (h • (c.out⁻¹ • σ q))
  simp only [hfH, ENNReal.tsum_mul_left, hwH, mul_one]

include hπ hσ hr ho hp C in
/-- The ambient atlas supplies a normalized weight for every stabilizer,
including the infinite-index stabilizers of simple curves. -/
theorem measuredOrbitCharts_exists_subgroup_weight :
    ∃ w : X → ℝ≥0∞, Measurable w ∧ (∀ x, (∑' h : H, w (h • x)) = 1) ∧
      ∀ f : X → ℝ≥0∞, Measurable f → (∀ (h : H) x, f (h • x) = f x) →
        (∫⁻ q, ∑' c : K ⧸ H, f (c.out⁻¹ • σ q) ∂ν) = ∫⁻ x, f x * w x ∂μ := by
  classical
  let _ : Countable (K ⧸ H) := (QuotientGroup.mk_surjective (s := H)).countable
  obtain ⟨v, hv, hv₁⟩ := exists_measurable_orbit_weight μ ν π hπ ho C
  let w (x : X) := ∑' c : K ⧸ H, v (c.out • x)
  have hw : Measurable w := Measurable.tsum fun c : K ⧸ H => hv.comp (hp c.out).measurable
  have hwH (x : X) : (∑' h : H, w (h • x)) = 1 := by
    let e := (Equiv.prodComm H (K ⧸ H)).trans
      ((subgroupOrbitEnumeration H).trans (Equiv.inv K))
    rw [← hv₁ x, ← e.tsum_eq (fun k : K => v (k • x)), ENNReal.tsum_prod']
    rw [← (Equiv.inv H).tsum_eq (fun h : H => w (h • x))]
    refine tsum_congr fun h => tsum_congr fun c => ?_
    change v (c.out • ((h : K)⁻¹ • x)) = v ((((h : K) * c.out⁻¹)⁻¹) • x)
    rw [mul_inv_rev, inv_inv, mul_smul]
  refine ⟨w, hw, hwH, ?_⟩
  exact fun f hf hi =>
    measuredOrbitCharts_lintegral_coset_weight μ ν π σ hπ hσ hr ho hp C H f w hf hw hi hwH

end WP.V5.BoundaryRelabelProposal
