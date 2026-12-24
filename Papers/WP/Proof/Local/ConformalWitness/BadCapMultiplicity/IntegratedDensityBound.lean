import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.BoundaryUpper
import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.PlanarCoefficient
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The exact scalar integral and summable series on the right of (X.3),
with the original per-area density (X.2), genus-zero coefficients and area. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory Asymptotics
open scoped Topology
universe u v

namespace WP.V5.Local.ConformalWitness.BadCapMultiplicity

open WP.External WP.RandomGeometry WP.V5.CoefficientsVolume.PlanarCap

/-- The exact cap area with `j+2` cusps. -/
def localFiniteCapArea (j : ℕ) : ℝ := 2*Real.pi*((j:ℝ)+1)

/-- The numerical density in (X.2), with the original positive WP volume
and boundary factor. Identification with an actual cap intensity is separate. -/
def localCapWaistDensity (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (j : ℕ) (L : ℝ) : ℝ :=
  lam/(areaDensity lam*localP*localX lam)*L*boundaryProfile lam L*
    (capCoefficient P G L j*(localX lam)^(j+2))

private theorem actual_cap_coefficient_continuous_nonnegative_lengths
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (j : ℕ) :
    ContinuousOn (fun L=>capCoefficient P G L j) (Ici 0) := by
  let D := (2*Real.pi^2)^j*((j+2).factorial:ℝ)
  have hModel : Continuous (fun L : Fin (j+3)→ℝ=>boundaryVolumeModel P 0 (j+3) L) := by
    unfold boundaryVolumeModel
    fun_prop
  have hL : Continuous (capLengths j) := by
    apply continuous_pi
    intro i
    change Continuous (fun L : ℝ=>capLengths j L i)
    by_cases hi : i.val=j+2
    · simp only [capLengths, hi, ite_true]
      exact continuous_id
    · simpa only [capLengths,hi,ite_false] using (continuous_const : Continuous (fun _ : ℝ=>(0:ℝ)))
  apply ((hModel.comp hL).div_const D).continuousOn.congr
  intro L hL₀
  change wpVolume G 0 (j+3) (capLengths j L)/D=boundaryVolumeModel P 0 (j+3) (capLengths j L)/D
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G 0 (j+3) _ (by unfold Stable; omega)]
  intro i
  by_cases hi : i.val=j+2
  · simpa [capLengths,hi] using hL₀
  · simp [capLengths,hi]

theorem local_cap_waist_density_continuousOn
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (lam : ℝ) (hlam : 0≤lam) (j : ℕ) :
    ContinuousOn (localCapWaistDensity P G lam j) (Ici 0) := by
  have hY : densityY lam∈Icc (0:ℝ) y₀ :=
    ⟨(Analysis.densityY_spec lam hlam).1.1,(Analysis.densityY_spec lam hlam).1.2.le⟩
  have hb' : Continuous (fun L : ℝ => boundaryFactor (densityY lam) L) := by
    let y : Icc (0 : ℝ) y₀ := ⟨densityY lam, hY⟩
    have hp : Continuous (fun L : ℝ => (y, L)) :=
      (continuous_const : Continuous (fun _ : ℝ => y)).prodMk
        (continuous_id : Continuous (fun L : ℝ => L))
    have hc := boundaryFactor_joint_continuous.comp hp
    exact hc
  have hm : Continuous (fun L : ℝ => lam / (areaDensity lam * localP * localX lam) * L) :=
    continuous_const.mul continuous_id
  have hc : ContinuousOn (fun L : ℝ => capCoefficient P G L j * localX lam ^ (j + 2)) (Ici 0) :=
    (actual_cap_coefficient_continuous_nonnegative_lengths P G j).mul continuousOn_const
  unfold localCapWaistDensity boundaryProfile
  exact (hm.mul hb').continuousOn.mul hc

private theorem exp_half_power_series_summable (d : ℝ) (hd : 0<d) :
    Summable (fun j : ℕ=>((j:ℝ)+2)^(1/2:ℝ)*Real.exp (-d*((j:ℝ)+2))) := by
  have hG : Summable (fun j : ℕ=>Real.exp (-(d/2)*((j:ℝ)+2))) := by
    have hs := (summable_geometric_of_lt_one (Real.exp_pos (-d/2)).le
        (Real.exp_lt_one_iff.mpr (by linarith : -d/2<0)))
    apply ((summable_nat_add_iff 2).mpr hs).congr
    intro j
    rw [←Real.exp_nat_mul,Nat.cast_add,Nat.cast_ofNat]
    congr 1
    ring
  have hJ : Tendsto (fun j : ℕ=>(j:ℝ)+2) atTop atTop := tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hT := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) (d/2) (by positivity)).comp hJ
  apply summable_of_isBigO_nat hG
  apply Asymptotics.IsBigOWith.isBigO (c:=1)
  rw [isBigOWith_iff]
  change ∀ᶠ j : ℕ in atTop, ‖((j : ℝ) + 2) ^ (1 / 2 : ℝ) * Real.exp (-d * ((j : ℝ) + 2))‖ ≤
    1 * ‖Real.exp (-(d / 2) * ((j : ℝ) + 2))‖
  filter_upwards [hT.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with j hj
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),one_mul]
  change ((j : ℝ) + 2) ^ (1 / 2 : ℝ) * Real.exp (-(d / 2) * ((j : ℝ) + 2)) ≤ 1 at hj
  have h := mul_le_mul_of_nonneg_right hj (Real.exp_pos (-(d/2)*((j:ℝ)+2))).le
  rw [mul_assoc,←Real.exp_add,show -(d/2)*((j:ℝ)+2)+ -(d/2)*((j:ℝ)+2) = -d*((j:ℝ)+2) by ring] at h
  simpa only [one_mul] using h

/-- The numerical second line of (X.3), with the exact (h^2), the
(k^{1/2}) factor and the exact exponential decrement. -/
theorem actual_bad_cap_integrated_density_tail (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (hlam : 0<lam) :
    ∃ C : ℝ,0<C ∧ ∀ h : ℝ,0<h → h≤capSubcriticalExponent lam/(4*Real.pi) →
      let f (j : ℕ) := localFiniteCapArea j * ∫ L in 0..(h*localFiniteCapArea j),
        localCapWaistDensity P G lam j L
      let w (j : ℕ) := ((j:ℝ)+2)^(1/2:ℝ)*
        Real.exp (-(capSubcriticalExponent lam-2*Real.pi*h)*((j:ℝ)+2))
      Summable f ∧ Summable w ∧ (∑' j,f j)≤C*h^2*(∑' j,w j) := by
  let x := localX lam
  let ξ := capSubcriticalExponent lam
  let m := lam/(areaDensity lam*localP*x)
  have hX : 0<x ∧ x<xCritical := by
    have hx := (Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1
    rw [show 2*(lam/2)=lam by ring] at hx
    exact hx
  have hξ : 0<ξ := Real.log_pos ((lt_div_iff₀ hX.1).mpr (by simpa only [one_mul] using hX.2))
  have hm : 0 < m := by
    dsimp only [m,areaDensity,localP]
    exact div_pos hlam (mul_pos (mul_pos (by positivity) (by positivity)) hX.1)
  have hY : densityY lam∈Icc (0:ℝ) y₀ :=
    ⟨(Analysis.densityY_spec lam hlam.le).1.1,(Analysis.densityY_spec lam hlam.le).1.2.le⟩
  obtain ⟨B,hB,hWeight⟩ := actual_planar_cap_subcritical_weight_upper P G
  let C := m*B*(2*Real.pi)^3/2
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro h hh hH
  dsimp only
  let δ := ξ-2*Real.pi*h
  have hδ : 0<δ := by
    have hle := (le_div_iff₀ (by positivity : 0<4*Real.pi)).mp hH
    dsimp only [δ]
    nlinarith only [hξ,hle]
  let w (j : ℕ) := ((j:ℝ)+2)^(1/2:ℝ)*Real.exp (-δ*((j:ℝ)+2))
  let f (j : ℕ) := localFiniteCapArea j * ∫ L in 0..(h*localFiniteCapArea j),localCapWaistDensity P G lam j L
  have hw : Summable w := exp_half_power_series_summable δ hδ
  have hBnd (j : ℕ) : 0≤f j ∧ f j≤C*h^2*w j := by
    let k := (j:ℝ)+2
    let A := localFiniteCapArea j
    let a := h*A
    let b := m*B*k^(-5/2:ℝ)*Real.exp (-ξ*k)
    have hk : 0<k := by dsimp only [k]; positivity
    have hA : 0<A := by dsimp only [A,localFiniteCapArea]; positivity
    have ha : 0<a := mul_pos hh hA
    have hb : 0<b := by dsimp only [b]; positivity
    have hI : IntervalIntegrable (localCapWaistDensity P G lam j) volume 0 a :=
      ((local_cap_waist_density_continuousOn P G lam hlam.le j).mono (by rw [uIcc_of_le ha.le]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hNonneg (L : ℝ) (hL : 0≤L) : 0≤localCapWaistDensity P G lam j L := by
      have h := (actual_boundary_factor_upper (densityY lam) L hY hL).1
      have hC := cap_coefficient_nonneg P G L j
      change 0 ≤ m * L * boundaryFactor (densityY lam) L * (capCoefficient P G L j * x ^ (j + 2))
      exact mul_nonneg (mul_nonneg (mul_nonneg hm.le hL) h)
        (mul_nonneg hC (pow_nonneg hX.1.le _))
    refine ⟨mul_nonneg hA.le (intervalIntegral.integral_nonneg ha.le (fun L hL=>hNonneg L hL.1)),?_⟩
    have hMono (L : ℝ) (hL : L∈Icc 0 a) :
        localCapWaistDensity P G lam j L≤(b*Real.exp a)*L := by
      have hCap : capCoefficient P G L j*x^(j+2)≤Real.exp (L/2)*(B*k^(-5/2:ℝ)*Real.exp (-ξ*k)) := by
        calc
          _ ≤ (Real.exp (L/2)*primitivePlanarWeight P (j+2))*x^(j+2) :=
            mul_le_mul_of_nonneg_right (cap_coefficient_upper P G L hL.1 j) (pow_nonneg hX.1.le _)
          _ = Real.exp (L/2)*(primitivePlanarWeight P (j+2)*x^(j+2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hWeight x hX.1 j) (Real.exp_pos _).le
      have hProf := actual_boundary_factor_upper (densityY lam) L hY hL.1
      have hp : 0≤capCoefficient P G L j*x^(j+2) :=
        mul_nonneg (cap_coefficient_nonneg P G L j) (pow_nonneg hX.1.le _)
      change m*L*boundaryFactor (densityY lam) L*(capCoefficient P G L j*x^(j+2))≤(b*Real.exp a)*L
      calc
        _ ≤ m*L*(Real.exp (L/2)*(Real.exp (L/2)*(B*k^(-5/2:ℝ)*Real.exp (-ξ*k)))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hProf.2 hCap hp (Real.exp_pos _).le)
            (mul_nonneg hm.le hL.1)
        _ = (b*Real.exp L)*L := by
          rw [←mul_assoc (Real.exp (L/2)),←Real.exp_add,show L/2+L/2=L by ring]
          dsimp only [b]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL.2) hb.le) hL.1
    have hi : (∫ L in 0..a, localCapWaistDensity P G lam j L) ≤
        ∫ L in 0..a, (b * Real.exp a) * L :=
      intervalIntegral.integral_mono_on ha.le hI
        ((continuous_const.mul continuous_id).intervalIntegrable _ _) hMono
    rw [intervalIntegral.integral_const_mul,integral_id] at hi
    simp only [zero_pow (by norm_num : (2:ℕ)≠0),sub_zero] at hi
    have hAk : A≤2*Real.pi*k := by
      dsimp only [A,k,localFiniteCapArea]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hCube : A^3≤(2*Real.pi)^3*k^3 := by rw [←mul_pow]; gcongr
    have hPower : k^3*k^(-5/2:ℝ)=k^(1/2:ℝ) := by
      rw [← Real.rpow_natCast k 3, ← Real.rpow_add hk]
      norm_num
    have hRate : Real.exp (-ξ*k)*Real.exp a≤Real.exp (-δ*k) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp only [δ,a]
      nlinarith only [mul_le_mul_of_nonneg_left hAk hh.le]
    calc
      f j ≤ A*((b*Real.exp a)*(a^2/2)) := mul_le_mul_of_nonneg_left hi hA.le
      _ = (m*B/2)*h^2*((A^3*k^(-5/2:ℝ))*(Real.exp (-ξ*k)*Real.exp a)) := by dsimp only [a,b]; ring
      _ ≤ (m*B/2)*h^2*((((2*Real.pi)^3*k^3)*k^(-5/2:ℝ))*Real.exp (-δ*k)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hCube (by positivity)) hRate (by positivity) (by positivity)
      _ = C*h^2*w j := by rw [mul_assoc _ (k^3),hPower]; dsimp only [C,w,k]; ring
  have hf : Summable f := Summable.of_nonneg_of_le (fun j=>(hBnd j).1) (fun j=>(hBnd j).2) (hw.mul_left _)
  refine ⟨hf,hw,?_⟩
  change (∑' j, f j) ≤ C * h ^ 2 * ∑' j, w j
  rw [←tsum_mul_left]
  exact hf.tsum_le_tsum (fun j=>(hBnd j).2) (hw.mul_left _)

end WP.V5.Local.ConformalWitness.BadCapMultiplicity
