import Papers.WP.Proof.HigherOrder.FiniteAsymptoticUniqueness

noncomputable section
namespace WP.V5.Spectral.CoefficientIdentification
open Filter Finset
open scoped Topology

/-- A genuine fixed finite-order remainder controls every lower prefix of the
SAME finite coefficient vector. No consistency across separately indexed
coefficient constructions is assumed. -/
theorem finite_prefix_remainder_restrict (f scale a:ℕ→ℝ)(R:ℕ)
    (hscale:Tendsto scale atTop atTop)
    (hrem:∃C:ℝ,0<C ∧ ∃G:ℕ,∀g≥G,0<scale g ∧
      |f g-∑j∈range (R+1),a j/(scale g)^j| ≤ C/(scale g)^(R+1)) :
    ∀K≤R,∃C:ℝ,0<C ∧ ∃G:ℕ,∀g≥G,0<scale g ∧
      |f g-∑j∈range (K+1),a j/(scale g)^j| ≤ C/(scale g)^(K+1) := by
  obtain ⟨C,hC,G,hG⟩:=hrem
  obtain ⟨G₁,hG₁⟩:=eventually_atTop.mp (hscale.eventually (eventually_ge_atTop (1:ℝ)))
  intro K hK
  let M:ℝ:=∑j∈Ico (K+1) (R+1),|a j|
  have hM:0 ≤ M:=sum_nonneg (fun j _=>abs_nonneg _)
  refine ⟨C+M,by linarith,max G G₁,?_⟩
  intro g hg
  have h₀:=hG g ((le_max_left _ _).trans hg)
  have hs1:=hG₁ g ((le_max_right _ _).trans hg)
  have hs:0<scale g:=h₀.1
  have hpow:(scale g)^(K+1) ≤ (scale g)^(R+1):=pow_le_pow_right₀ hs1 (by omega)
  have htail:|∑j∈Ico (K+1) (R+1),a j/(scale g)^j| ≤ M/(scale g)^(K+1):=by
    calc
      _ ≤ ∑j∈Ico (K+1) (R+1),|a j/(scale g)^j|:=abs_sum_le_sum_abs _ _
      _ ≤ ∑j∈Ico (K+1) (R+1),|a j|/(scale g)^(K+1):=by
        apply sum_le_sum
        intro j hj
        rw [abs_div,abs_of_pos (pow_pos hs _)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hs _)
          (pow_le_pow_right₀ hs1 (mem_Ico.mp hj).1)
      _ = _:=by dsimp [M];rw [sum_div]
  have hid:f g-∑j∈range (K+1),a j/(scale g)^j =
      (f g-∑j∈range (R+1),a j/(scale g)^j)+
        ∑j∈Ico (K+1) (R+1),a j/(scale g)^j:=by
    rw [←sum_range_add_sum_Ico _ (show K+1 ≤ R+1 by omega)]
    ring
  refine ⟨hs,?_⟩
  rw [hid]
  calc
    _ ≤ |f g-∑j∈range (R+1),a j/(scale g)^j|+
        |∑j∈Ico (K+1) (R+1),a j/(scale g)^j|:=abs_add_le _ _
    _ ≤ C/(scale g)^(R+1)+M/(scale g)^(K+1):=add_le_add h₀.2 htail
    _ ≤ C/(scale g)^(K+1)+M/(scale g)^(K+1):=add_le_add
      (div_le_div_of_nonneg_left hC.le (pow_pos hs _) hpow) le_rfl
    _ = _:=by ring

/-- Two genuine order-R remainders identify the entire finite coefficient
vector, using the existing generic finite vector-valued uniqueness theorem. -/
theorem fixed_finite_inverse_coefficients_unique (f scale a b:ℕ→ℝ)(R:ℕ)
    (hscale:Tendsto scale atTop atTop)
    (ha:∃C:ℝ,0<C ∧ ∃G:ℕ,∀g≥G,0<scale g ∧
      |f g-∑j∈range (R+1),a j/(scale g)^j| ≤ C/(scale g)^(R+1))
    (hb:∃C:ℝ,0<C ∧ ∃G:ℕ,∀g≥G,0<scale g ∧
      |f g-∑j∈range (R+1),b j/(scale g)^j| ≤ C/(scale g)^(R+1)) :
    ∀j≤R,a j=b j := by
  have hconvert (a:ℕ→ℝ)(h:∃C:ℝ,0<C ∧ ∃G:ℕ,∀g≥G,0<scale g ∧
      |f g-∑j∈range (R+1),a j/(scale g)^j| ≤ C/(scale g)^(R+1)) :
      ∀K≤R,∃C:ℝ,0<C ∧ ∃G:ℕ,∀g≥G,0<scale g ∧
        ‖f g-∑j∈range (K+1),((scale g)^j)⁻¹ • a j‖ ≤ C/(scale g)^(K+1):=by
    intro K hK
    obtain ⟨C,hC,G,hG⟩:=finite_prefix_remainder_restrict f scale a R hscale h K hK
    refine ⟨C,hC,G,?_⟩
    intro g hg
    have hh:=hG g hg
    refine ⟨hh.1,?_⟩
    simpa only [Real.norm_eq_abs,smul_eq_mul,div_eq_mul_inv,mul_comm] using hh.2
  exact WP.HigherOrder.finite_vector_inverse_power_expansion_unique f scale a b hscale R
    (hconvert a ha) (hconvert b hb)

end WP.V5.Spectral.CoefficientIdentification
