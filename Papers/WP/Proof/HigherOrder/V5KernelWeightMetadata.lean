import Papers.WP.Proof.HigherOrder.V5KernelLabelMetadata

set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter PowerSeries WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining
open scoped Topology BigOperators

lemma kernel_moments_children_shifts_counts_proved (P : PsiTheory) :
    ∃ (Ω : Set ℂ) (ρ C0 Amax : ℝ) (M : ℕ),
      PolynomialKernelControl P Ω ρ C0 Amax ∧ 1 ≤ C0 ∧
      2 ≤ M ∧ Real.exp (2/(M : ℝ)) < ρ ∧
      Summable (fun n : ℕ => ρ⁻¹^n*Real.exp (2*((n : ℝ)+1)/(M : ℝ))) ∧
      0 < polynomialMomentConstant ρ C0 M ∧
      PolynomialMomentControl Ω M (polynomialMomentConstant ρ C0 M) ∧
      (∀ i j t l k : ℕ, ∀ d : List ℕ, i ≤ j → k < d.length → 1 ≤ t+d[k]!+l →
        profileOrderWeight (M : ℝ) i (mergerProfile t d l k) ≤
          profileOrderWeight (M : ℝ) j (t::d)+l) ∧
      (∀ i j t l u : ℕ, ∀ d : List ℕ, i ≤ j → u < t+l-1 →
        profileOrderWeight (M : ℝ) i (contractionProfile t d l u) ≤
          profileOrderWeight (M : ℝ) j (t::d)+l) ∧
      (∀ i j t l u : ℕ, ∀ d : List ℕ, ∀ I : Finset ℕ, i ≤ j → u < t+l-1 →
        profileOrderWeight (M : ℝ) i ((t+l-2-u)::selectedNat d I) ≤
          profileOrderWeight (M : ℝ) j (t::d)+l) ∧
      (∀ i j p q r : ℕ, q ≤ p+r → i+r ≤ j →
        scalarOrderWeight (M : ℝ) i q ≤ scalarOrderWeight (M : ℝ) j p) ∧
      (∀ i j p d : ℕ, i ≤ j →
        profileOrderWeight (M : ℝ) i (d::List.replicate p 0) ≤
          scalarOrderWeight (M : ℝ) j p+d+1) ∧
      (∀ i j p : ℕ, 1 ≤ p → i ≤ j →
        profileOrderWeight (M : ℝ) i (1::List.replicate (p-1) 0) ≤
          scalarOrderWeight (M : ℝ) j p+1) ∧
      (∀ i j p : ℕ, i ≤ j → scalarOrderWeight (M : ℝ) i (p+2) ≤
        scalarOrderWeight (M : ℝ) j p+2) ∧
      (∀ factors : List (ℝ × ℕ), ∀ c0 : ℝ, 0 ≤ c0 →
        (∀ ca ∈ factors, |ca.1| ≤ c0) → ∀ q : ℕ,
        |PowerSeries.coeff q (actualRationalShiftProduct factors)| ≤
          (((actualShiftExponent factors+q : ℕ) : ℝ)*c0)^q/(q.factorial : ℝ)) ∧
      (∀ factors : List (ℝ × ℕ), ∀ j r i q : ℕ,
        1 ≤ j → r+i+q = j → actualShiftExponent factors ≤ r+i →
        (∀ ca ∈ factors, |ca.1| ≤ (max 1 r : ℕ)) →
        ∀ S : ℝ, (j : ℝ) ≤ S →
        |PowerSeries.coeff q (actualRationalShiftProduct factors)| ≤ S^(2*q)/(q.factorial : ℝ)) ∧
      (∀ j t : ℕ, ∀ d : List ℕ,
        (∑ k ∈ Finset.range d.length, (2*(d[k]! : ℝ)+1)) ≤
          2*profileOrderWeight (M : ℝ) j (t::d)) ∧
      (∀ j t l : ℕ, ∀ d : List ℕ, ((t+l-1 : ℕ) : ℝ) ≤
        profileOrderWeight (M : ℝ) j (t::d)+l) ∧
      (∀ j : ℕ, ∀ d : List ℕ, (d.sum : ℝ) ≤ profileOrderWeight (M : ℝ) j d) ∧
      (∀ p j g s r : ℕ, ∀ d : List ℕ, 1 ≤ p → r = 2*g+s →
        1 ≤ r → r ≤ j → (d.length = s+1 ∨ d.length = s+2) →
        Stable g d.length → ∀ z ∈ Ω,
        (Nat.choose (p-1) s : ℝ)*‖WP.Analysis.complexSmallW P kernelReferenceRoot g d z‖ ≤
          C0^r*(p : ℝ)^s*Real.Gamma (r : ℝ)/(s.factorial : ℝ) ∧
        C0^r*(p : ℝ)^s*Real.Gamma (r : ℝ)/(s.factorial : ℝ) ≤ C0^r*((p+r : ℕ) : ℝ)^r ∧
        C0^r*((p+r : ℕ) : ℝ)^r ≤ C0^r*scalarOrderWeight (M : ℝ) j p^r) := by
  obtain ⟨Ω,ρ,C0,Amax,M,hkernel,hC0,hM,hgap,hseries,hpos,hmoment⟩ := actual_kernel_moment_metadata_prefix P
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  refine ⟨Ω,ρ,C0,Amax,M,hkernel,hC0,hM,hgap,hseries,hpos,hmoment,
    merger_order_weight (M : ℝ) hM0,
    handle_order_weight (M : ℝ) hM0,
    separating_order_weight (M : ℝ) hM0,
    scalar_order_weight_shift (M : ℝ) hM1,
    dilaton_order_weight (M : ℝ) hM0,
    kdv_order_weight (M : ℝ) hM0,
    descent_order_weight (M : ℝ) hM0,
    rational_shift_product_coeff_bound,
    rational_shift_product_normalized,
    merger_count_le_order_weight (M : ℝ) hM0,
    pair_count_le_order_weight (M : ℝ) hM0,
    canonical_path_count_le_order_weight (M : ℝ) hM0,?_⟩
  intro p j g s r d hp hr hr1 hrj hlen hs z hz
  exact actual_bounded_component_label_metadata P Ω ρ C0 Amax hkernel hC0 M p j g s r
    hM d hp hr hr1 hrj hlen hs z hz

end WP.HigherOrder.V5
