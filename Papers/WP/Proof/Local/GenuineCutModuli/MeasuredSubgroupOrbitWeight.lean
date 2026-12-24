import Papers.WP.Proof.Local.GenuineCutModuli.MeasuredGroupOrbitUnfolding

/-! A finite-index subgroup weight is obtained by summing the genuine
ambient orbit weight over the original marking cosets. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open MeasureTheory
open scoped ENNReal

namespace WP.V5.BoundaryRelabelProposal

variable {K X : Type*} [Group K] [Countable K] [MulAction K X] [MeasurableSpace X]

private def leftCosetProductEquiv (H : Subgroup K) : (K ⧸ H) × H ≃ K :=
  Equiv.ofBijective (fun a : (K ⧸ H) × H => a.1.out * (a.2 : K)) (by
    have hClass (a : K ⧸ H) (g : H) : QuotientGroup.mk (s := H) (a.out * (g : K)) = a := by
      have h : QuotientGroup.mk (s := H) (a.out * (g : K)) = QuotientGroup.mk a.out := by
        apply QuotientGroup.eq.mpr
        have hg : (a.out * (g : K))⁻¹ * a.out = (g : K)⁻¹ := by group
        exact hg.symm ▸ H.inv_mem g.property
      exact h.trans (Quotient.out_eq a)
    constructor
    · rintro ⟨a,g⟩ ⟨b,h⟩ he
      obtain rfl : a = b := (hClass a g).symm.trans
        ((congrArg (QuotientGroup.mk (s := H)) he).trans (hClass b h))
      exact congrArg (a, ·) (Subtype.ext (mul_left_cancel he))
    · intro g
      let a : K ⧸ H := QuotientGroup.mk g
      have hd : a.out⁻¹ * g ∈ H := QuotientGroup.eq.mp (Quotient.out_eq a)
      exact ⟨(a,⟨a.out⁻¹ * g,hd⟩), mul_inv_cancel_left a.out g⟩)

/-- Passing to the finite-index subgroup gives unit total weight on each
subgroup orbit. Its integral for an ambient-invariant test increases by
exactly the original geometric coset index. -/
theorem exists_measurable_finiteIndexOrbit_weight (H : Subgroup K) [Finite (K ⧸ H)]
    (μ : Measure X) (hPres : ∀ g : K, MeasurePreserving (fun x : X => g • x) μ μ)
    (w : X → ℝ≥0∞) (hw : Measurable w) (hW : ∀ x, (∑' g : K, w (g • x)) = 1) :
    ∃ v : X → ℝ≥0∞, Measurable v ∧ (∀ x, (∑' h : H, v (h • x)) = 1) ∧
      ∀ f : X → ℝ≥0∞, Measurable f → (∀ (g : K) (x : X), f (g • x) = f x) →
        (∫⁻ x, f x * v x ∂μ) = (Nat.card (K ⧸ H) : ℝ≥0∞) * (∫⁻ x, f x * w x ∂μ) := by
  classical
  let _ : Countable (K ⧸ H) := (QuotientGroup.mk_surjective (s := H)).countable
  let e := (Equiv.prodComm H (K ⧸ H)).trans (leftCosetProductEquiv H)
  let v (x : X) : ℝ≥0∞ := ∑' c : K ⧸ H, w (c.out • x)
  have hv (c : K ⧸ H) : Measurable (fun x : X => w (c.out • x)) :=
    hw.comp (hPres c.out).measurable
  refine ⟨v,Measurable.tsum hv,?_,?_⟩
  · intro x
    rw [← hW x, ← e.tsum_eq (fun g : K => w (g • x)), ENNReal.tsum_prod']
    simp only [v,Subgroup.smul_def]
    apply tsum_congr
    intro h
    apply tsum_congr
    intro c
    change w (c.out • ((h : K) • x)) = w ((c.out * (h : K)) • x)
    rw [mul_smul]
  · intro f hf hF
    simp_rw [v, ← ENNReal.tsum_mul_left]
    rw [lintegral_tsum (f := fun (c : K ⧸ H) (x : X) => f x * w (c.out • x))
      (fun c => (hf.mul (hv c)).aemeasurable)]
    have hInt (c : K ⧸ H) : (∫⁻ x, f x * w (c.out • x) ∂μ) = ∫⁻ x, f x * w x ∂μ := by
      calc
        _ = ∫⁻ x, f (c.out • x) * w (c.out • x) ∂μ := by simp_rw [hF]
        _ = _ := (hPres c.out).lintegral_comp (hf.mul hw)
    simp_rw [hInt]
    let _ : Fintype (K ⧸ H) := Fintype.ofFinite _
    simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card,nsmul_eq_mul]

end WP.V5.BoundaryRelabelProposal
