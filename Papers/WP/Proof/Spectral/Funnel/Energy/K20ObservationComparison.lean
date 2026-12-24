import Papers.WP.Proof.Spectral.Funnel.Energy.CuspAnnularMean

/-! The physical cusp comparison and the exact square-root normalization
used in the model ground-state observation (K.20). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.CuspFourier WP.V5.Task2.CriticalMoving
open scoped MatrixGroups UpperHalfPlane ENNReal

/-- Transfer a point with a bounded genuine lift to the normalized first
cusp annulus. The explicit comparison input is the ordinary upstairs
Cheng–Yau consequence, applied to this same ground state. -/
theorem actual_point_le_annulus_mean_of_upstairs_harnack
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : γ∈primitiveParabolics Γ) (P : SL(2,ℝ))
    (hFrame : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1)
    (u : ActualPDE.Surface Γ→ℂ) (k : ℝ) (hk : 0<k) (hk' : k≤1/2)
    (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (hPos : ∀ p, (u p).im=0 ∧ 0<(u p).re)
    (hHarnack : ∀ z q : ℍ, (u (OrbitSurface.projection Γ z)).re≤
      Real.exp (2*dist z q)*(u (OrbitSurface.projection Γ q)).re)
    (D : ℝ)
    (hTrace : ∀ t∈Ico (0:ℝ) 1, ∃ q : ℍ, dist q UpperHalfPlane.I≤D ∧
      OrbitSurface.projection Γ q=OrbitSurface.projection Γ
        (P • logarithmicCuspPoint 4 (by norm_num) (0,t)))
    (z : ℍ) (hz : dist z UpperHalfPlane.I≤D) :
    let A := physicalCuspAnnulus Γ P 4 (4*Real.exp 1)
    ‖u (OrbitSurface.projection Γ z)‖≤Real.exp (4*D)*
      ((∫ p in A, (u p).re ∂ActualPDE.surfaceArea Γ)/(ActualPDE.surfaceArea Γ A).toReal) := by
  dsimp only
  let A := physicalCuspAnnulus Γ P 4 (4*Real.exp 1)
  let f (t : ℝ) := (actualLogCuspPullback Γ u P 4 (by norm_num) (0,t)).re
  let a := (u (OrbitSurface.projection Γ z)).re
  have ha : 0<a := (hPos _).2
  have hNorm : ‖u (OrbitSurface.projection Γ z)‖=a := by
    have he : u (OrbitSurface.projection Γ z)=(a:ℂ) := by
      apply Complex.ext <;> simp [a,(hPos _).1]
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  rw [hNorm]
  have hCont : Continuous f :=
    Complex.continuous_re.comp ((actual_log_cusp_eigen_equation Γ u P 4 (by norm_num) _ hu).1.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hInt : IntegrableOn f (Ico (0:ℝ) 1) :=
    hCont.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hAvg : a≤∫ t in Ico (0:ℝ) 1,Real.exp (4*D)*f t := by
    have hConst : IntegrableOn (fun _ : ℝ=>a) (Ico (0:ℝ) 1) := integrableOn_const (by simp) (by simp)
    have hC : (∫ _ in Ico (0:ℝ) 1,a)=a := by simp [MeasureTheory.measureReal_def]
    rw [←hC]
    apply setIntegral_mono_on hConst (hInt.const_mul _) measurableSet_Ico
    intro t ht
    obtain ⟨q,hq,hEq⟩ := hTrace t ht
    have hD : dist z q≤2*D := by
      have h := dist_triangle z UpperHalfPlane.I q
      rw [dist_comm UpperHalfPlane.I q] at h
      linarith
    have hExp : Real.exp (2*dist z q)≤Real.exp (4*D) :=
      Real.exp_le_exp.mpr (by linarith)
    have h := (hHarnack z q).trans (mul_le_mul_of_nonneg_right hExp (hPos _).2.le)
    rw [hEq] at h
    exact h
  rw [integral_const_mul] at hAvg
  have hAnn := (actual_cusp_quarter_annulus_mean_le Γ γ hγ P hFrame u k hk hk' hu
    (fun p=>(hPos p).2.le)).2
  exact hAvg.trans (mul_le_mul_of_nonneg_left hAnn (Real.exp_nonneg _))

/-- The exact mass inequality from the three ends and the common
comparison bound produce the square-root and polynomial factors of (K.20). -/
theorem k20_observation_lower_of_normalized_mass (s w k m L ℓ : ℝ)
    (hs : 0 < s) (hw : 3 ≤ w) (hk : 0 < k) (hk₂ : k ≤ 1 / 2) (hm : 0 ≤ m)
    (hMass : 1 ≤ (2 * Real.pi + (s + 1 / 2) / (2 * k)) *
      (Real.exp (4 * (L + ℓ * Real.log w)) * m) ^ 2) :
    (Real.exp (-4 * L) / Real.sqrt (Real.pi + 1)) *
      Real.sqrt (k / (1 + s)) * w ^ (-4 * ℓ) ≤ m := by
  let E := Real.exp (4*(L+ℓ*Real.log w))
  have hw₀ : 0<w := by linarith
  have hE : 0<E := Real.exp_pos _
  have hD : 0<1+s := by linarith
  have hK : 0<2*k := by positivity
  have hC : 0<Real.pi+1 := by linarith [Real.pi_pos]
  have hUpper : 2*Real.pi+(s+1/2)/(2*k) ≤ (Real.pi+1)*(1+s)/k := by
    apply (mul_le_mul_iff_of_pos_left hK).mp
    have h₁ : 4*k*Real.pi≤2*Real.pi := by nlinarith [mul_nonneg (show 0≤1/2-k by linarith) Real.pi_pos.le]
    rw [mul_add,mul_div_cancel₀ _ hK.ne']
    calc
      _ ≤ 2*Real.pi+(s+1/2) := by linarith
      _ ≤ 2*(Real.pi+1)*(1+s) := by nlinarith [mul_nonneg Real.pi_pos.le hs.le]
      _ = 2*k*((Real.pi+1)*(1+s)/k) := by field_simp
  have hM : 1≤((Real.pi+1)*(1+s)/k)*(E*m)^2 :=
    hMass.trans (mul_le_mul_of_nonneg_right hUpper (sq_nonneg _))
  have hS : Real.sqrt (k/(1+s))/Real.sqrt (Real.pi+1)≤E*m := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg hE.le hm)).mp
    rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hC.le]
    apply (mul_le_mul_iff_of_pos_left (by positivity : 0<(Real.pi+1)*(1+s)/k)).mp
    convert hM using 1
    field_simp
  have hP : E*w^(-4*ℓ)=Real.exp (4*L) := by
    rw [Real.rpow_def_of_pos hw₀,←Real.exp_add]
    congr 1
    ring
  have hK' : E * ((Real.exp (-4*L)/Real.sqrt (Real.pi+1))*
      Real.sqrt (k/(1+s))*w^(-4*ℓ))=Real.sqrt (k/(1+s))/Real.sqrt (Real.pi+1) := by
    calc
      _ = (E*w^(-4*ℓ))*Real.exp (-4*L)*
        (Real.sqrt (k/(1+s))/Real.sqrt (Real.pi+1)) := by ring
      _ = _ := by
        rw [hP,←Real.exp_add,show 4*L+(-4*L)=0 by ring,Real.exp_zero,one_mul]
  apply (mul_le_mul_iff_of_pos_left hE).mp
  rwa [hK']

end WP.V5.Spectral.FunnelModes
