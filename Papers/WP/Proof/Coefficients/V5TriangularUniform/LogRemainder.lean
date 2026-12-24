import Papers.WP.Proof.Coefficients.V5TriangularUniform.CubicTaylor

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.TriangularUniform
open Set Filter MeasureTheory WP.Task2.CoefficientsWindows WP.V5.CoefficientsVolume.TriangularPMF
open scoped Topology

lemma source_variance_bounds (p : PMF ℕ) (z c C : ℝ) (hh : TriangularHypotheses p z c C) :
    c*z≤lawVariance p ∧ lawVariance p≤C*z :=
  ⟨hh.2.2.1.trans (variance_two_atom_lower_proof p hh.2.1),hh.2.2.2.1⟩

lemma source_logarithmic_remainder (p : PMF ℕ) (z c C : ℝ) (hC : 0<C)
    (hh : TriangularHypotheses p z c C) :
    ∃ ℓ : ℝ→ℂ,ℓ 0=0 ∧
      (∀ θ∈Icc (-Real.pi) Real.pi,Complex.exp (ℓ θ)=lawCharacteristic p θ) ∧
      ∀ θ∈Icc (-Real.pi) Real.pi,
        ‖ℓ θ-Complex.I*(lawMean p:ℂ)*θ+(lawVariance p:ℂ)*(θ:ℂ)^2/2‖≤C*z*|θ|^3 := by
  obtain ⟨hz,hsecond,_,_,_,ℓ,hd,hzero,he,hthird⟩ := hh
  have h0 : (0:ℝ)∈Icc (-Real.pi) Real.pi := by constructor <;>linarith [Real.pi_pos]
  have hfirst := lift_first_jet p hsecond ℓ (hd 0 h0).1 hzero he
  have hsecondjet := lift_second_jet p hsecond ℓ (fun θ hθ => (hd θ hθ).1) (hd 0 h0).2.1 hzero he
  refine ⟨ℓ,hzero,he,?_⟩
  intro θ hθ
  have hsub : uIcc (0:ℝ) θ⊆Icc (-Real.pi) Real.pi := by
    intro x hx
    exact ⟨(le_min h0.1 hθ.1).trans hx.1,hx.2.trans (max_le h0.2 hθ.2)⟩
  have hb := cubic_error_of_third_deriv ℓ θ (C*z) (mul_nonneg hC.le hz.le)
    (fun x hx => (hd x (hsub hx)).1) (fun x hx => (hd x (hsub hx)).2.1)
    (fun x hx => (hd x (hsub hx)).2.2) (fun x hx => hthird x (hsub hx))
  convert hb using 1
  congr 1
  rw [hzero,hfirst,hsecondjet]
  ring

end WP.V5.CoefficientsVolume.TriangularUniform
