import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MaassSelbergRadialBoundary
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The exact diagonal Maaß–Selberg expression follows from its analytic
physical boundary germ by a genuine difference quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Set Filter
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

/-- The original quadratic energy difference at the critical parameter
keeps precisely the radial Wronskian derivative on the diagonal. -/
theorem maass_selberg_diagonal_from_boundary_germ
    (Q W : ℂ→ℂ) (s₀ D : ℂ) (hNZ : 2*s₀-1≠0)
    (hQ : ContinuousAt Q s₀) (hW₀ : W s₀=0) (hW : HasDerivAt W D s₀)
    (hPair : ∀ᶠ s in 𝓝[≠] s₀, (s*(1-s)-s₀*(1-s₀))*Q s= -W s) :
    Q s₀=D/(2*s₀-1) := by
  have hS := hW.tendsto_slope
  have hT : Tendsto (fun s => (s+s₀-1)*Q s) (𝓝[≠] s₀) (𝓝 ((2*s₀-1)*Q s₀)) := by
    have hF : ContinuousAt (fun s : ℂ => s+s₀-1) s₀ :=
      (continuousAt_id.add continuousAt_const).sub continuousAt_const
    have hP : ContinuousAt (fun s => (s+s₀-1)*Q s) s₀ := hF.mul hQ
    rw [two_mul]
    exact hP.tendsto.mono_left nhdsWithin_le_nhds
  have hEq : slope W s₀ =ᶠ[𝓝[≠] s₀] (fun s => (s+s₀-1)*Q s) := by
    filter_upwards [hPair,(self_mem_nhdsWithin : ({s₀} : Set ℂ)ᶜ∈𝓝[≠] s₀)] with s h hs
    have hNe : s-s₀≠0 := sub_ne_zero.mpr hs
    have hW' : W s=(s-s₀)*((s+s₀-1)*Q s) := by
      calc
        W s = -((s*(1-s)-s₀*(1-s₀))*Q s) := by rw [h,neg_neg]
        _ = _ := by ring
    rw [slope_def_field,hW₀,sub_zero,hW']
    exact mul_div_cancel_left₀ _ hNe
  have hD := tendsto_nhds_unique (hS.congr' hEq) hT
  exact (eq_div_iff hNZ).mpr (by rw [mul_comm]; exact hD.symm)

/-- The diagonal of the physical boundary model has the exact
logarithmic term, scattering derivative, and oscillatory boundary term. -/
theorem maass_selberg_diagonal_trace_readout
    (Q : ℂ→ℂ) (s₀ L n c₀ : ℂ) (A C : ℂ→ℂ) (A₁ C₁ : ℂ)
    (hNZ : 2*s₀-1≠0) (hQ : ContinuousAt Q s₀)
    (hA : HasDerivAt A A₁ s₀) (hC : HasDerivAt C C₁ s₀) (hA₀ : A s₀=n)
    (hPair : ∀ᶠ s in 𝓝[≠] s₀, (s*(1-s)-s₀*(1-s₀))*Q s=
      -((s+s₀-1)*n*Complex.exp ((s-s₀)*L)+
        (1-s-s₀)*A s*Complex.exp ((s₀-s)*L)+
        (s-s₀)*c₀*Complex.exp ((s+s₀-1)*L)+
        (s₀-s)*C s*Complex.exp ((1-s-s₀)*L))) :
    Q s₀ = 2*n*L-A₁+
      (c₀*Complex.exp ((2*s₀-1)*L)-C s₀*Complex.exp ((1-2*s₀)*L))/(2*s₀-1) := by
  obtain ⟨hW₀,hW⟩ := maass_selberg_wronskian_trace_derivative s₀ L n c₀ A C A₁ C₁ hA hC hA₀
  rw [maass_selberg_diagonal_from_boundary_germ Q _ s₀ _ hNZ hQ hW₀ hW hPair]
  field_simp [hNZ]
  ring

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
