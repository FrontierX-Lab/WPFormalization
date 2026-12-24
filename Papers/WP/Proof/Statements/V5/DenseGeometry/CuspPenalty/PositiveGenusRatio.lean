import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.PositiveGenusTilt
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.PositiveGenusGamma
import Papers.WP.Proof.Coefficients.V5StableEnvelope.PositiveMarking

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace WP.V5.DenseGeometry.PositiveGenus
open Set WP.Analysis WP.TightSeparating WP.V5.Stage1.StableEnvelope

lemma component_log (k p : ℕ) (hs : Stable k p) (x : ℝ)
    (hx : x ∈ Ico (0:ℝ) xCritical) :
    Real.log (componentScale k p (inverseY x)) = -(k:ℝ)*Real.log 4 -
      (complexity k p:ℝ)*Real.log (endpointZ x) +
      ((p:ℝ)/2)*Real.log (endpointRho x)+Real.log (gammaWeight (complexity k p)) := by
  have hY := (inverseY_branch x hx).1
  have hZ := marked_Z_pos _ hY
  have hR := r_pos _ hY
  have hΓ := gammaWeight_pos (complexity k p) (by unfold Stable complexity at *;omega)
  have h4 : 0 < (4:ℝ)⁻¹^k := by positivity
  have hp : 0 < (Z (inverseY x))⁻¹^(complexity k p) := by positivity
  have hρ := Real.rpow_pos_of_pos hR ((p:ℝ)/2)
  unfold componentScale
  simp only [Real.rpow_eq_pow]
  rw [Real.log_mul (mul_pos (mul_pos h4 hp) hρ).ne' hΓ.ne',
    Real.log_mul (mul_pos h4 hp).ne' hρ.ne',Real.log_mul h4.ne' hp.ne',
    Real.log_pow,Real.log_pow,Real.log_inv,Real.log_inv,Real.log_rpow hR]
  dsimp only [endpointRho,endpointZ]
  ring

lemma component_pair_ratio (g i j r : ℕ) (hi : 1  ≤  i) (hj : 1  ≤  j) (hr : 1  ≤  r)
    (he : i+j+r=g+1) (x t : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical)
    (ht : t ∈ Ioo (0:ℝ) xCritical) :
    componentScale i r (inverseY t)*componentScale j r (inverseY x)/componentScale g 1 (inverseY x) =
      Real.exp (((r:ℝ)-1)*Real.log 4+Real.log (endpointZ x)+
        ((r:ℝ)-1/2)*Real.log (endpointRho x)-
        (complexity i r:ℝ)*(Real.log (endpointZ t)-Real.log (endpointZ x))+
        ((r:ℝ)/2)*(Real.log (endpointRho t)-Real.log (endpointRho x))) *
      (gammaWeight (complexity i r)*gammaWeight (complexity j r)/gammaWeight (2*g-1)) := by
  have hg : 2 ≤ g := by omega
  have hsi : Stable i r := by unfold Stable;omega
  have hsj : Stable j r := by unfold Stable;omega
  have hsg : Stable g 1 := by unfold Stable;omega
  have hci := componentScale_pos i r hsi _ (inverseY_branch t ⟨ht.1.le,ht.2⟩).1
  have hcj := componentScale_pos j r hsj _ (inverseY_branch x ⟨hx.1.le,hx.2⟩).1
  have hcg := componentScale_pos g 1 hsg _ (inverseY_branch x ⟨hx.1.le,hx.2⟩).1
  have hai : 1 ≤ complexity i r := by unfold complexity;omega
  have haj : 1 ≤ complexity j r := by unfold complexity;omega
  have hag : 1 ≤ 2*g-1 := by omega
  have hΓ : 0 < gammaWeight (complexity i r)*gammaWeight (complexity j r)/gammaWeight (2*g-1) :=
    div_pos (mul_pos (gammaWeight_pos _ hai) (gammaWeight_pos _ haj)) (gammaWeight_pos _ hag)
  have heR : (i:ℝ)+(j:ℝ)+(r:ℝ)=(g:ℝ)+1 := by exact_mod_cast he
  have hsum : complexity i r+complexity j r+1=complexity g 1 := by unfold complexity;omega
  have hsumR : (complexity i r:ℝ)+(complexity j r:ℝ)+1=(complexity g 1:ℝ) := by exact_mod_cast hsum
  have hpc : complexity g 1=2*g-1 := by unfold complexity;omega
  have hlog : Real.log (componentScale i r (inverseY t)*componentScale j r (inverseY x)/componentScale g 1 (inverseY x)) =
      (((r:ℝ)-1)*Real.log 4+Real.log (endpointZ x)+
        ((r:ℝ)-1/2)*Real.log (endpointRho x)-
        (complexity i r:ℝ)*(Real.log (endpointZ t)-Real.log (endpointZ x))+
        ((r:ℝ)/2)*(Real.log (endpointRho t)-Real.log (endpointRho x)))+
      Real.log (gammaWeight (complexity i r)*gammaWeight (complexity j r)/gammaWeight (2*g-1)) := by
    rw [Real.log_div (mul_pos hci hcj).ne' hcg.ne',Real.log_mul hci.ne' hcj.ne',
      component_log i r hsi t ⟨ht.1.le,ht.2⟩,component_log j r hsj x ⟨hx.1.le,hx.2⟩,
      component_log g 1 hsg x ⟨hx.1.le,hx.2⟩,
      Real.log_div (mul_pos (gammaWeight_pos _ hai) (gammaWeight_pos _ haj)).ne'
        (gammaWeight_pos _ hag).ne',Real.log_mul (gammaWeight_pos _ hai).ne' (gammaWeight_pos _ haj).ne',
      ←hpc]
    norm_num only [Nat.cast_one]
    linear_combination -(Real.log 4)*heR - (Real.log (endpointZ x))*hsumR
  rw [←Real.exp_log (div_pos (mul_pos hci hcj) hcg),hlog,Real.exp_add,Real.exp_log hΓ]

lemma actual_marked_pair_bound (P : PsiTheory) :
    ∃ A : ℝ, 0 < A ∧ ∀ g i j r : ℕ, 1 ≤ i → 1 ≤ j → 1 ≤ r → i+j+r=g+1 →
      ∀ B D x v : ℝ, 0  ≤  B → 0  ≤  D → 0  ≤  v → x ∈ Ioo (0:ℝ) xCritical →
      x*Real.exp v ∈ Ioo (0:ℝ) xCritical →
      |Real.log (endpointRho x)|+|Real.log (endpointZ x)| ≤ D →
      |Real.log (endpointRho (x*Real.exp v))-Real.log (endpointRho x)| ≤ B*v →
      |Real.log (endpointZ (x*Real.exp v))-Real.log (endpointZ x)| ≤ B*v →
      Real.exp (v*(complexity i r:ℝ))*
        (markedF P i r (x*Real.exp v)*markedF P j r x/markedF P g 1 x)  ≤ 
      A*Real.exp ((Real.log 4+2*D)*(r:ℝ))*
        Real.exp ((1+3/2*B)*v*(complexity i r:ℝ))*
        (gammaWeight (complexity i r)*gammaWeight (complexity j r)/gammaWeight (2*g-1)) := by
  obtain ⟨C,hC,hupper⟩ := all_positive_marking_component_envelope P
  obtain ⟨c,hc,hlower⟩ := parent_component_lower P
  refine ⟨C^2/c,by positivity,?_⟩
  intro g i j r hi hj hr he B D x v hB hD hv hx ht hlogs hρ hZ
  have hg : 2 ≤ g := by omega
  have hsi : Stable i r := by unfold Stable;omega
  have hsj : Stable j r := by unfold Stable;omega
  have hsg : Stable g 1 := by unfold Stable;omega
  have hYi := (inverseY_branch _ ⟨ht.1.le,ht.2⟩).1
  have hYj := (inverseY_branch _ ⟨hx.1.le,hx.2⟩).1
  have huI := hupper i r hr hsi _ hYi
  have huJ := hupper j r hr hsj _ hYj
  have hl := hlower g hsg _ hYj
  rw [(inverseY_branch _ ⟨ht.1.le,ht.2⟩).2] at huI
  rw [(inverseY_branch _ ⟨hx.1.le,hx.2⟩).2] at huJ hl
  have hCI := componentScale_pos i r hsi _ hYi
  have hCJ := componentScale_pos j r hsj _ hYj
  have hCG := componentScale_pos g 1 hsg _ hYj
  have hFI : 0 < markedF P i r (x*Real.exp v) := markedF_positive_cusp_weight P i r hr hsi _ ⟨ht.1.le,ht.2⟩
  have hFJ : 0 < markedF P j r x := markedF_positive_cusp_weight P j r hr hsj _ ⟨hx.1.le,hx.2⟩
  have hnum := mul_le_mul huI huJ hFJ.le (mul_pos hC hCI).le
  have hm : markedF P i r (x*Real.exp v)*markedF P j r x/markedF P g 1 x  ≤ 
      (C^2/c)*(componentScale i r (inverseY (x*Real.exp v))*componentScale j r (inverseY x)/componentScale g 1 (inverseY x)) := by
    calc _ ≤ (C*componentScale i r (inverseY (x*Real.exp v))*(C*componentScale j r (inverseY x)))/
        markedF P g 1 x := div_le_div_of_nonneg_right hnum ((mul_pos hc hCG).trans_le hl).le
         _ ≤ (C*componentScale i r (inverseY (x*Real.exp v))*(C*componentScale j r (inverseY x)))/
          (c*componentScale g 1 (inverseY x)) := div_le_div_of_nonneg_left
          (mul_nonneg (mul_pos hC hCI).le (mul_pos hC hCJ).le) (mul_pos hc hCG) hl
         _ = _ := by field_simp
  have hri : (r:ℝ) ≤ complexity i r := by exact_mod_cast (show r ≤ complexity i r by unfold complexity;omega)
  have hrR : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hiR : 0  ≤  (complexity i r:ℝ) := Nat.cast_nonneg _
  have hz0 : Real.log (endpointZ x) ≤ D := by linarith [le_abs_self (Real.log (endpointZ x)),abs_nonneg (Real.log (endpointRho x))]
  have hr0 : Real.log (endpointRho x) ≤ D := by linarith [le_abs_self (Real.log (endpointRho x)),abs_nonneg (Real.log (endpointZ x))]
  have hfour : 0  ≤  Real.log 4 := (Real.log_pos (by norm_num : (1:ℝ)<4)).le
  have hExp : v*(complexity i r:ℝ)+
      (((r:ℝ)-1)*Real.log 4+Real.log (endpointZ x)+((r:ℝ)-1/2)*Real.log (endpointRho x)-
        (complexity i r:ℝ)*(Real.log (endpointZ (x*Real.exp v))-Real.log (endpointZ x))+
        ((r:ℝ)/2)*(Real.log (endpointRho (x*Real.exp v))-Real.log (endpointRho x)))  ≤ 
      (Real.log 4+2*D)*(r:ℝ)+(1+3/2*B)*v*(complexity i r:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hr0 (show 0  ≤  (r:ℝ)-1/2 by linarith)
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hρ).2 (show 0  ≤  (r:ℝ)/2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left (abs_le.mp hZ).1 hiR
    have h4 := mul_le_mul_of_nonneg_right hri (mul_nonneg hB hv)
    nlinarith
  have hΓ : 0  ≤  gammaWeight (complexity i r)*gammaWeight (complexity j r)/gammaWeight (2*g-1) := by
    exact div_nonneg (mul_nonneg (gammaWeight_pos _ (by unfold complexity;omega)).le
      (gammaWeight_pos _ (by unfold complexity;omega)).le) (gammaWeight_pos _ (by omega)).le
  calc
    _  ≤  Real.exp (v*(complexity i r:ℝ))*((C^2/c)*
      (componentScale i r (inverseY (x*Real.exp v))*componentScale j r (inverseY x)/componentScale g 1 (inverseY x))) :=
        mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    _ = (C^2/c)*Real.exp (v*(complexity i r:ℝ)+
      (((r:ℝ)-1)*Real.log 4+Real.log (endpointZ x)+((r:ℝ)-1/2)*Real.log (endpointRho x)-
        (complexity i r:ℝ)*(Real.log (endpointZ (x*Real.exp v))-Real.log (endpointZ x))+
        ((r:ℝ)/2)*(Real.log (endpointRho (x*Real.exp v))-Real.log (endpointRho x))))*
      (gammaWeight (complexity i r)*gammaWeight (complexity j r)/gammaWeight (2*g-1)) := by
        rw [component_pair_ratio g i j r hi hj hr he x (x*Real.exp v) hx ht]
        conv_rhs => rw [Real.exp_add]
        ring
    _  ≤  _ := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (show 0 ≤ C^2/c by positivity)) hΓ
      simpa only [Real.exp_add,mul_assoc] using h

end WP.V5.DenseGeometry.PositiveGenus
