import Papers.WP.Proof.Coefficients.V5FixedGenusTails.PlanarTails
import Papers.WP.Proof.Coefficients.V5PlanarCapSeries.ZeroAndBound
import Papers.WP.Proof.Local.V5Parameters

/-! The literal planar cap coefficient majorant used in (X.3). The powers
and the exponential decrement come from the original critical coefficient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter Asymptotics
open scoped Topology
universe u v

namespace WP.V5.Local.ConformalWitness.BadCapMultiplicity

open WP.External WP.RandomGeometry WP.V5.Stage1.FixedGenusTails WP.V5.CoefficientsVolume.PlanarCap
open WP.Task2.CoefficientsWindows

/-- The original weighted cap coefficients satisfy the `k^(-5/2)` critical
majorant at every finite size `k = j+2`. -/
theorem actual_planar_cap_critical_weight_upper (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ C : ℝ,0<C ∧ ∀ j : ℕ,
      primitivePlanarWeight P (j+2)*xCritical^(j+2)≤C*((j:ℝ)+2)^(-5/2:ℝ) := by
  let f (j : ℕ) := primitivePlanarWeight P (j+2)*xCritical^(j+2)
  let w (j : ℕ) := ((j:ℝ)+2)^(-5/2:ℝ)
  have hw (j : ℕ) : 0<w j := Real.rpow_pos_of_pos (by positivity) _
  have hxc : 0<xCritical := WP.Analysis.xCritical_pos_parameter
  have hF (j : ℕ) : 0≤f j := mul_nonneg (primitive_planar_weight_nonneg P j) (pow_nonneg hxc.le _)
  obtain ⟨C,hC,hBig⟩ := (fixed_genus_critical_coefficient_bigO P G 0 1).exists_nonneg
  obtain ⟨N,hN⟩ := eventually_atTop.mp hBig.bound
  have hTail (j : ℕ) (hj : N≤j) : f j≤C*w j := by
    have hh := hN (j+2) (by omega)
    rw [planar_phi_first_cap_coefficient P j] at hh
    have he : ((5*((0:ℕ):ℝ)-5)/2+(1:ℕ)-1:ℝ) = -5/2 := by norm_num
    have hp : 0<Real.rpow (((j+2:ℕ):ℝ)+1) (-5/2) := Real.rpow_pos_of_pos (by positivity) _
    rw [he,Real.norm_eq_abs,abs_of_nonneg (hF j),Real.norm_eq_abs,abs_of_pos hp] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num : (-5/2:ℝ)≤0)
    · change 0<(j:ℝ)+2
      positivity
    · change 0<((j+2:ℕ):ℝ)+1
      positivity
    · change (j:ℝ)+2≤((j+2:ℕ):ℝ)+1
      push_cast
      linarith
  let B := 1+C+∑ j ∈ Finset.range N,f j/w j
  have hsum : 0≤∑ j ∈ Finset.range N,f j/w j := Finset.sum_nonneg (fun j _=>div_nonneg (hF j) (hw j).le)
  refine ⟨B,by dsimp only [B];linarith,?_⟩
  intro j
  by_cases hj : N≤j
  · exact (hTail j hj).trans (mul_le_mul_of_nonneg_right (by dsimp only [B];linarith) (hw j).le)
  · have hOne : f j/w j≤∑ k ∈ Finset.range N,f k/w k := Finset.single_le_sum
      (fun k _=>div_nonneg (hF k) (hw k).le) (Finset.mem_range.mpr (not_le.mp hj))
    apply (div_le_iff₀ (hw j)).mp
    exact hOne.trans (by dsimp only [B];linarith)

/-- With the original subcritical exponent `xi = log(xc/x)`, the desired
pointwise estimate remains exact at every cusp count. -/
theorem actual_planar_cap_subcritical_weight_upper (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ C : ℝ,0<C ∧ ∀ (x : ℝ),0<x → ∀ j : ℕ,
      primitivePlanarWeight P (j+2)*x^(j+2)≤
        C*((j:ℝ)+2)^(-5/2:ℝ)*Real.exp (-Real.log (xCritical/x)*((j:ℝ)+2)) := by
  obtain ⟨C,hC,hBound⟩ := actual_planar_cap_critical_weight_upper P G
  refine ⟨C,hC,?_⟩
  intro x hx j
  have hxc : 0<xCritical := WP.Analysis.xCritical_pos_parameter
  have he : Real.exp (-Real.log (xCritical/x))=x/xCritical := by
    rw [Real.exp_neg,Real.exp_log (div_pos hxc hx),inv_div]
  have hPower : Real.exp (-Real.log (xCritical/x)*((j:ℝ)+2)) = (x/xCritical)^(j+2) := by
    rw [←show ((j+2:ℕ):ℝ)=(j:ℝ)+2 by push_cast;rfl,mul_comm,Real.exp_nat_mul,he]
  rw [hPower]
  have hh := mul_le_mul_of_nonneg_right (hBound j) (pow_nonneg (div_nonneg hx.le hxc.le) (j+2))
  rw [mul_assoc,←mul_pow,mul_div_cancel₀ _ hxc.ne'] at hh
  exact hh

end WP.V5.Local.ConformalWitness.BadCapMultiplicity
