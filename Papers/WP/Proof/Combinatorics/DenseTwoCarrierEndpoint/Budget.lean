import Papers.WP.Proof.RandomGeometry.V5Dense.DenseEndpointVariance

set_option autoImplicit false
noncomputable section
open scoped Classical Topology
namespace WP.V5.DenseTwoCarrier
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts

/-- Uniform actual saddle budget, including the original n-1 and 2g-1.
The constant and critical interval precede ALL integer g>=1 and n>=2. -/
theorem actual_genus_cusp_endpoint_budget :
    ∃ x0 : ℝ, 0<x0 ∧ x0<xCritical ∧ ∀g n : ℕ, 1 ≤ g → 2 ≤ n →
      primitiveSaddleX g n∈Ioo x0 xCritical →
      (g:ℝ)/(n:ℝ) ≤ 2*(1-primitiveSaddleX g n/xCritical) := by
  have he : ∀ᶠx in 𝓝[<] xCritical,(1/2:ℝ) ≤ (1-x/xCritical)*Psi x :=
    epsilon_mean_critical.eventually_const_le (by norm_num)
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp he
  let x0 : ℝ := max (xCritical/2) (xCritical-δ/2)
  have hx0 : 0<x0 := (half_pos Analysis.xCritical_pos_parameter).trans_le (le_max_left _ _)
  have hx0c : x0<xCritical := max_lt_iff.mpr
    ⟨half_lt_self Analysis.xCritical_pos_parameter,by linarith⟩
  refine ⟨x0,hx0,hx0c,?_⟩
  intro g n hg hn hx
  let x : ℝ := primitiveSaddleX g n
  let eps : ℝ := 1-x/xCritical
  have hLower : (1/2:ℝ) ≤ eps*Psi x := by
    apply he ?_ hx.2
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hx.2)]
    have hh : xCritical-δ/2 ≤ x0 := le_max_right _ _
    linarith [hx.1]
  have heps : 0<eps := sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx.2)
  have hcenter := exact_saddle_center g n hg hn
  rw [primitive_complexity g hg,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one] at hcenter
  have hcn : (n:ℝ)=1+(2*(g:ℝ)-1)*Psi x := by
    dsimp only [x]
    linarith
  have hgR : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hnr : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ha : 0 ≤ eps*Psi x := (by norm_num : (0:ℝ) ≤ 1/2).trans hLower
  have h1 := mul_le_mul_of_nonneg_left hLower (Nat.cast_nonneg g : 0 ≤ (g:ℝ))
  have h2 := mul_le_mul_of_nonneg_right (show (g:ℝ) ≤ 2*(g:ℝ)-1 by linarith) ha
  have hEq : eps*(n:ℝ)=eps+(2*(g:ℝ)-1)*(eps*Psi x) := by rw [hcn];ring
  have hscale : (g:ℝ)/2 ≤ eps*(n:ℝ) := by rw [hEq];linarith
  apply (div_le_iff₀ hnr).mpr
  change (g:ℝ) ≤ 2*eps*(n:ℝ)
  linarith

end WP.V5.DenseTwoCarrier
