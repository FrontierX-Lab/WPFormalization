import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentDual

/-! Orthogonal component averaging and the exact mass coefficient of (Q.11). -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.V5.Stage1.PruningComponentMass

variable {V H : Type*} [Fintype V] [Fintype H] [DecidableEq H]

/-- The exact mass decomposition for the fibers of the high-component map. -/
theorem component_mass_variance (component : V → H) (m a : V → ℝ) :
    let fibers := fun h => Finset.univ.filter (fun v => component v = h)
    let mass := fun h => ∑ v ∈ fibers h, m v
    let mean := fun h => (∑ v ∈ fibers h, m v * a v) / mass h
    (∑ v, m v * a v ^ 2) =
      (∑ h, mass h * mean h ^ 2) +
        ∑ h, ∑ v ∈ fibers h, m v * (a v - mean h) ^ 2 := by
  dsimp only
  rw [← Finset.sum_add_distrib, ← Finset.sum_fiberwise Finset.univ component]
  apply Finset.sum_congr rfl
  intro h _
  let S := Finset.univ.filter (fun v => component v = h)
  let M := ∑ v ∈ S, m v
  let N := ∑ v ∈ S, m v * a v
  let c := N / M
  change (∑ v ∈ S, m v * a v ^ 2) = M * c ^ 2 + ∑ v ∈ S, m v * (a v - c) ^ 2
  have hexpand :
      (∑ v ∈ S, m v * (a v - c) ^ 2) =
        (∑ v ∈ S, m v * a v ^ 2) - 2 * c * N + c ^ 2 * M := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hexpand]
  by_cases hM : M = 0
  · simp [c, hM]
  · have hmean : c * M = N := div_mul_cancel₀ _ hM
    rw [← hmean]
    ring

/-- The Q.8 mass estimate and Q.10 variance bound give the paper's precise
coefficient on the mass of the component averages. -/
theorem component_mass_lower (M V N E C b γ D τ K Λ : ℝ)
    (hC : 0 ≤ C) (hb : 0 < b) (hγ : 0 < γ) (hD : 0 ≤ D)
    (hτ : 0 < τ) (hK : 0 ≤ K)
    (hmass : N ≤ (1 + C * b) * (M + V) + C * γ⁻¹ * E)
    (hvariance : V ≤ C * D * (τ⁻¹ + K / (b * γ)) * E)
    (henergy : E ≤ Λ * N) :
    ((1 - C * Λ / γ) / (1 + C * b) -
      C * D * Λ * (τ⁻¹ + K / (b * γ))) * N ≤ M := by
  have hden : 0 < 1 + C * b := by positivity
  have hvarNonneg : 0 ≤ C * D * (τ⁻¹ + K / (b * γ)) := by positivity
  have hvar := hvariance.trans (mul_le_mul_of_nonneg_left henergy hvarNonneg)
  have hcore :
      (1 - C * Λ / γ) / (1 + C * b) * N ≤ M + V := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have hgrad := mul_le_mul_of_nonneg_left henergy
      (show 0 ≤ C * γ⁻¹ by positivity)
    simp only [div_eq_mul_inv] at *
    linarith only [hmass, hgrad]
  linarith only [hcore, hvar]

/-- Apply (Q.11) to the same piece means and high components. -/
theorem averaged_mass_lower (component : V → H) (m a : V → ℝ)
    (N E C b γ D τ K Λ : ℝ)
    (hC : 0 ≤ C) (hb : 0 < b) (hγ : 0 < γ) (hD : 0 ≤ D)
    (hτ : 0 < τ) (hK : 0 ≤ K)
    (hmass : N ≤ (1 + C * b) * (∑ v, m v * a v ^ 2) + C * γ⁻¹ * E)
    (henergy : E ≤ Λ * N) :
    let fibers := fun h => Finset.univ.filter (fun v => component v = h)
    let mass := fun h => ∑ v ∈ fibers h, m v
    let mean := fun h => (∑ v ∈ fibers h, m v * a v) / mass h
    (∑ h, ∑ v ∈ fibers h, m v * (a v - mean h) ^ 2) ≤
      C * D * (τ⁻¹ + K / (b * γ)) * E →
    ((1 - C * Λ / γ) / (1 + C * b) -
      C * D * Λ * (τ⁻¹ + K / (b * γ))) * N ≤ ∑ h, mass h * mean h ^ 2 := by
  dsimp only
  intro hvariance
  rw [component_mass_variance component m a] at hmass
  exact component_mass_lower _ _ _ _ _ _ _ _ _ _ _ hC hb hγ hD hτ hK hmass hvariance henergy

/-- Averaging on each high component is linear on the entire complex low
space, including the constant function. -/
def componentAverage (component : V → H) (m : V → ℝ) : (V → ℂ) →ₗ[ℂ] (H → ℂ) where
  toFun a h := (∑ v ∈ Finset.univ.filter (fun v => component v = h), (m v : ℂ) * a v) /
    ((∑ v ∈ Finset.univ.filter (fun v => component v = h), m v : ℝ) : ℂ)
  map_add' a c := by
    ext h
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' s a := by
    ext h
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem component_mass_variance_complex (component : V → H) (m : V → ℝ) (a : V → ℂ) :
    let fibers := fun h => Finset.univ.filter (fun v => component v = h)
    let mass := fun h => ∑ v ∈ fibers h, m v
    let mean := componentAverage component m a
    (∑ v, m v * ‖a v‖ ^ 2) =
      (∑ h, mass h * ‖mean h‖ ^ 2) +
        ∑ h, ∑ v ∈ fibers h, m v * ‖a v - mean h‖ ^ 2 := by
  have hRe := component_mass_variance component m (fun v => (a v).re)
  have hIm := component_mass_variance component m (fun v => (a v).im)
  dsimp only at hRe hIm ⊢
  have hReMean (h : H) : (componentAverage component m a h).re =
      (∑ v ∈ Finset.univ.filter (fun v => component v = h), m v * (a v).re) /
        ∑ v ∈ Finset.univ.filter (fun v => component v = h), m v := by
    simp only [componentAverage, LinearMap.coe_mk, AddHom.coe_mk, Complex.div_ofReal_re,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hImMean (h : H) : (componentAverage component m a h).im =
      (∑ v ∈ Finset.univ.filter (fun v => component v = h), m v * (a v).im) /
        ∑ v ∈ Finset.univ.filter (fun v => component v = h), m v := by
    simp only [componentAverage, LinearMap.coe_mk, AddHom.coe_mk, Complex.div_ofReal_im,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  simp only [Complex.sq_norm, Complex.normSq_apply, ← sq, Complex.sub_re, Complex.sub_im,
    hReMean, hImMean, mul_add, Finset.sum_add_distrib]
  linarith only [hRe, hIm]

/-- The exact mass comparison (Q.11) for complex low-space vectors. -/
theorem averaged_mass_lower_complex (component : V → H) (m : V → ℝ) (a : V → ℂ)
    (N E C b γ D τ K Λ : ℝ)
    (hC : 0 ≤ C) (hb : 0 < b) (hγ : 0 < γ) (hD : 0 ≤ D)
    (hτ : 0 < τ) (hK : 0 ≤ K)
    (hmass : N ≤ (1 + C * b) * (∑ v, m v * ‖a v‖ ^ 2) + C * γ⁻¹ * E)
    (henergy : E ≤ Λ * N) :
    let fibers := fun h => Finset.univ.filter (fun v => component v = h)
    let mass := fun h => ∑ v ∈ fibers h, m v
    let mean := componentAverage component m a
    (∑ h, ∑ v ∈ fibers h, m v * ‖a v - mean h‖ ^ 2) ≤
      C * D * (τ⁻¹ + K / (b * γ)) * E →
    ((1 - C * Λ / γ) / (1 + C * b) -
      C * D * Λ * (τ⁻¹ + K / (b * γ))) * N ≤ ∑ h, mass h * ‖mean h‖ ^ 2 := by
  dsimp only
  intro hvariance
  rw [component_mass_variance_complex component m a] at hmass
  exact component_mass_lower _ _ _ _ _ _ _ _ _ _ _ hC hb hγ hD hτ hK hmass hvariance henergy

end WP.V5.Stage1.PruningComponentMass
