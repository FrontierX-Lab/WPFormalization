import Papers.WP.Proof.Intersection.PositiveKernelPolynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
/-! The actual normalized amplitude is one finite nonnegative homogeneous
polynomial in the original theta variables, on the whole closed interval. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsPolynomialProof
open Set PositiveConvolution

theorem amplitude_kernel_polynomial_proved (P : PsiTheory) (g : ℕ) (d : List ℕ)
    (_hs : Stable g d.length) (hn : 1 ≤ d.length) (_hd : d.sum ≤ dimension g d.length) :
    ∃ Q : MvPolynomial ℕ ℝ, (∀ m, 0 ≤ Q.coeff m) ∧
      Q.IsHomogeneous (complexity g d.length) ∧
      ∀ Y ∈ Icc (0:ℝ) y₀, MvPolynomial.eval (theta Y) Q = normalized P g d Y := by
  obtain ⟨F,hF,hEval⟩ := exists_signed_kernel_polynomial P g (d.map Int.ofNat)
    (by simpa only [List.length_map] using hn)
  have hhom : F.IsHomogeneous (complexity g d.length) := by
    change MvPolynomial.IsWeightedHomogeneous (fun _ : ℕ => 1) F (complexity g d.length)
    simpa only [List.length_map] using hF.1
  refine ⟨MvPolynomial.map NNReal.toRealHom F,mapped_coefficient_nonneg F,
    hhom.map NNReal.toRealHom,?_⟩
  intro Y hY
  rw [←MvPolynomial.eval₂_eq_eval_map]
  change evalKernel (theta Y) F = normalized P g d Y
  have hpos : ∀ k ∈ d.map Int.ofNat, 0 ≤ k := by
    intro k hk
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hk
    exact Int.natCast_nonneg _
  simpa only [piSigned,ite_eq_left hpos,List.map_map,Function.comp_def,
    Int.ofNat_eq_natCast,Int.toNat_natCast,List.map_id'] using hEval Y hY

end WP.V5.FoundationsPolynomialProof
