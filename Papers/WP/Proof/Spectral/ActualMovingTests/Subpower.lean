import Mathlib
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ActualMovingTests
open Set Filter Asymptotics
open scoped Topology

/-- Literal subpower identity, not just big-O notation: the ACTUAL positive
factor C*c_g^(-p) equals g^(eta_g) with eta_g->0. No bound is assumed. -/
lemma inverse_scale_power_subpower (c : ℕ → ℝ)
    (hpos : ∀ᶠ g : ℕ in atTop, 0<c g)
    (hlog : (fun g : ℕ => Real.log (1/c g)) =o[atTop] (fun g => Real.log (g:ℝ)))
    (C : ℝ) (hC : 0<C) (p : ℕ) :
    ∃ eta : ℕ → ℝ, Tendsto eta atTop (𝓝 0) ∧
      ∀ᶠ g : ℕ in atTop, C*(c g)^(-(p:ℤ))=(g:ℝ)^(eta g) := by
  let eta : ℕ → ℝ := fun g => (Real.log C+(p:ℝ)*Real.log (1/c g))/Real.log (g:ℝ)
  have hconst : Tendsto (fun g : ℕ => Real.log C/Real.log (g:ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_const_log_atTop.comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero
  have heta : Tendsto eta atTop (𝓝 0) := by
    convert hconst.add (hlog.tendsto_div_nhds_zero.const_mul (p:ℝ)) using 1
    · funext g
      dsimp [eta]
      ring
    · simp
  refine ⟨eta,heta,?_⟩
  filter_upwards [hpos,eventually_ge_atTop 2] with g hc hg
  have hg1 : (1:ℝ)<g := by exact_mod_cast (show 1<g by omega)
  have hgpos : (0:ℝ)<g := zero_lt_one.trans hg1
  have hlg : Real.log (g:ℝ)≠0 := (Real.log_pos hg1).ne'
  have hf : 0<C*(c g)^(-(p:ℤ)) := mul_pos hC (zpow_pos hc _)
  have heq : Real.log (C*(c g)^(-(p:ℤ)))=Real.log C+(p:ℝ)*Real.log (1/c g) := by
    rw [Real.log_mul hC.ne' (zpow_ne_zero _ hc.ne'),Real.log_zpow,
      Real.log_div one_ne_zero hc.ne',Real.log_one]
    push_cast
    ring
  symm
  rw [Real.rpow_def_of_pos hgpos]
  have hh : Real.log (g:ℝ)*eta g=Real.log (C*(c g)^(-(p:ℤ))) := by
    rw [heq]
    dsimp [eta]
    field_simp
  rw [hh,Real.exp_log hf]

#print axioms inverse_scale_power_subpower
end WP.V5.Spectral.ActualMovingTests
