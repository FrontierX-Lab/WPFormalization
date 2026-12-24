import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelRetainedTruncation
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ParabolicAbelConstantNormalization
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ParabolicHarmonicLimit
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalParabolicAbelLogFubini
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ParabolicAbelFourierConstant

/-! The geometric finite part of the actual original compact Abel trace
includes precisely the same primitive catalogue and normalized digamma term. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Filter Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology ContDiff

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.AmbientSpectral WP.Geometry.HyperbolicModel WP.V5.Spectral.DetectorProof
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local notation "D" => C.lift.group
local notation "μ" => OrbitSurface.area D

/-- The geometric finite part on the literal retained original quotient.
The logarithmic subtraction is the same central Abel value that appears
in Maaß–Selberg, with the entire primitive-repetition trace retained. -/
theorem original_compact_abel_geometric_finite_part
    (hFin : μ univ≠⊤) (f H : ℝ→ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (hEven : Function.Even f)
    (T : ℝ) (hTpos : 0<T) (hSupp : ∀ u>T,f u=0)
    (hH : Integrable H) (hH₂ : Integrable (fun r => ‖H r‖*r^2))
    (hInv : ∀ u : ℝ,(∫ r : ℝ,H r*Real.cos (r*u))=2*Real.pi*f u)
    (hHalf : H 0=2*(∫ u in Ioi (0:ℝ),f u)) :
    Tendsto (fun Y : ℝ => (∫ p in retainedSourceCuspLocus C Y,orbitAbelKernel D f p p ∂μ)-
      (n:ℝ)*f 0*Real.log Y) atTop
      (𝓝 (Measure.real μ univ*radialKernel f 0+
        (n:ℝ)*(H 0/4-(1/(2*Real.pi))*∫ r : ℝ,H r*((Complex.digamma (1+Complex.I*(r:ℂ))).re+Real.log 2))+
        ∑' p : Classes.Primitive D×ℕ,Classes.length D p.1 /
          Real.sinh ((((p.2:ℝ)+1)*Classes.length D p.1)/2)*
            f (((p.2:ℝ)+1)*Classes.length D p.1))) := by
  have hT : 0≤T := hTpos.le
  let G (r : ℝ) := radialKernel f r*Real.cosh (r/2)
  let A (r : ℝ) := G (max 0 r)
  let w (r : ℝ) := Real.eulerMascheroniConstant+Real.log (2*Real.sinh (r/2))
  let V := ∑' p : Classes.Primitive D×ℕ, Classes.length D p.1 /
    Real.sinh ((((p.2:ℝ)+1)*Classes.length D p.1)/2)*
      f (((p.2:ℝ)+1)*Classes.length D p.1)
  have hG : ContinuousOn G (Ici (0:ℝ)) :=
    (radialKernel_continuousOn_physical f hf hEven T hT hSupp).mul
      (Real.continuous_cosh.comp (continuous_id.div_const 2)).continuousOn
  have hA : Continuous A := continuousOn_univ.mp
    (hG.comp (continuous_const.max continuous_id).continuousOn (fun r _ => (show (0:ℝ) ≤ max (0:ℝ) r from le_max_left _ _)))
  have hSame (r : ℝ) (hr : 0≤r) : A r=G r := by simp [A,max_eq_right hr]
  have hZero (r : ℝ) (hr : T<r) : G r=0 := by
    simp [G,radialKernel_zero_outside f T hSupp hr.le]
  have hiD : Integrable (deriv f) (volume : Measure ℝ) :=
    (hf.continuous_deriv (by simp)).integrable_of_hasCompactSupport hfc.deriv
  obtain ⟨hIntG,hInt⟩ := original_parabolic_abel_unweighted_fubini (deriv f)
    (hf.continuous_deriv (by simp)).measurable hiD.integrableOn
  change IntegrableOn G (Ioi (0:ℝ)) at hIntG
  change 2*(∫ r in Ioi (0:ℝ),G r)=-(∫ r in Ioi (0:ℝ),deriv f r) at hInt
  rw [hfc.integral_Ioi_deriv_eq (hf.of_le (by simp)) (b:=0),neg_neg] at hInt
  have hCompInt (v : ℝ→ℝ) (hv : IntegrableOn v (Ioi (0:ℝ)))
      (hz : ∀ r>T,v r=0) : (∫ r in Icc (0:ℝ) T,v r)=∫ r in Ioi (0:ℝ),v r := by
    rw [integral_Icc_eq_integral_Ioc,←Ioc_union_Ioi_eq_Ioi hT,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hv.mono_set Ioc_subset_Ioi_self) (hv.mono_set (Ioi_subset_Ioi hT))]
    have h : (∫ r in Ioi T,v r)=∫ r in Ioi T,(0:ℝ) :=
      setIntegral_congr_fun measurableSet_Ioi (fun r (hr : T<r) => hz r hr)
    rw [h,integral_zero,add_zero]
  have hCentral : 2*(∫ r in Icc (0:ℝ) T,A r)=f 0 := by
    rw [setIntegral_congr_fun measurableSet_Icc (fun r hr => hSame r hr.1),hCompInt G hIntG hZero]
    exact hInt
  have hdT (u : ℝ) (hu : T<u) : deriv f u=0 := by
    have h : f=ᶠ[𝓝 u] (fun _ => 0) := by
      filter_upwards [Ioi_mem_nhds hu] with r hr
      exact hSupp r hr
    rw [h.deriv_eq,deriv_const]
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA.continuousOn
  have hM₀ : 0≤M := (norm_nonneg _).trans (hM 0 ⟨le_rfl,hT⟩)
  have hHar := original_parabolic_harmonic_renormalized_limit T A hA.measurable M hM₀ hM
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous_deriv (by simp)).continuousOn
  have hN₀ : 0≤N := (norm_nonneg _).trans (hN 0 ⟨le_rfl,hT⟩)
  obtain ⟨hLogInt,hLogRead⟩ := original_parabolic_abel_log_fubini (deriv f)
    (hf.continuous_deriv (by simp)).measurable T N hTpos hN₀ hdT
    (fun u hu => hN u ⟨hu.1.le,hu.2⟩)
  change IntegrableOn (fun r => 2*G r*w r) (Ioi (0:ℝ)) at hLogInt
  change (∫ r in Ioi (0:ℝ),2*G r*w r) =
    -(∫ r in Ioi (0:ℝ),deriv f r*(Real.eulerMascheroniConstant+Real.log (Real.sinh (r/2)))) at hLogRead
  have hParabolic :
      2*(∫ r in Icc (0:ℝ) T,A r*w r) =
        H 0/4-(1/(2*Real.pi))*∫ r : ℝ,H r*((Complex.digamma (1+Complex.I*(r:ℂ))).re+Real.log 2) := by
    rw [←integral_const_mul]
    have he : (∫ r in Icc (0:ℝ) T,2*(A r*w r))=(∫ r in Ioi (0:ℝ),2*G r*w r) := by
      rw [←hCompInt (fun r => 2*G r*w r) hLogInt (fun r hr => by simp [hZero r hr])]
      apply setIntegral_congr_fun measurableSet_Icc
      exact fun r hr => by rw [hSame r hr.1]; ring
    rw [he,hLogRead]
    exact parabolic_abel_fourier_constant f H hf hfc T hSupp hH hH₂ hInv hHalf
  -- The cusp floor bound is on this fixed compact physical interval.
  let h (Y r : ℝ) := (harmonic ⌊2*Y*Real.sinh (r/2)⌋₊:ℝ)
  have hiA : IntegrableOn A (Icc (0:ℝ) T) := hA.continuousOn.integrableOn_compact isCompact_Icc
  have hI (Y : ℝ) (hY : 0≤Y) : IntegrableOn (fun r => A r*h Y r) (Icc (0:ℝ) T) := by
    let K := (harmonic ⌊2*Y*Real.sinh (T/2)⌋₊:ℝ)
    have hm : Measurable (h Y) :=
      (measurable_of_countable (fun k : ℕ => (harmonic k:ℝ))).comp (Nat.measurable_floor.comp (by fun_prop))
    apply (hiA.norm.mul_const K).mono' (hA.measurable.mul hm).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hF : ⌊2*Y*Real.sinh (r/2)⌋₊≤⌊2*Y*Real.sinh (T/2)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr
        (div_le_div_of_nonneg_right hr.2 (by norm_num))) (by positivity))
    have hNonneg : 0≤h Y r := by
      dsimp only [h]
      rw [harmonic_eq_sum_Icc,Rat.cast_sum]
      exact Finset.sum_nonneg fun k _ => by positivity
    have hKK : h Y r≤K := by
      dsimp only [h,K]
      rw [harmonic_eq_sum_Icc,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hF)
        fun k _ _ => by positivity
    change ‖A r*h Y r‖≤‖A r‖*K
    rw [norm_mul,Real.norm_of_nonneg hNonneg]
    exact mul_le_mul_of_nonneg_left hKK (norm_nonneg _)
  have hSub (Y : ℝ) (hY : 0≤Y) :
      (∫ r in Icc (0:ℝ) T,A r*(h Y r-Real.log Y)) =
        (∫ r in Icc (0:ℝ) T,A r*h Y r)-(∫ r in Icc (0:ℝ) T,A r)*Real.log Y := by
    simp_rw [mul_sub]
    rw [integral_sub (hI Y hY) (hiA.mul_const _),integral_mul_const]
  have hArea := ((tendsto_const_nhds (x:=Measure.real μ univ)).sub
    (tendsto_inv_atTop_zero.const_mul (n:ℝ))).mul_const (radialKernel f 0)
  have hLim := (hArea.add ((hHar.const_mul (2:ℝ)).const_mul (n:ℝ))).add_const V
  simp only [mul_zero,sub_zero] at hLim
  change Tendsto _ atTop (𝓝 (Measure.real μ univ*radialKernel f 0+
    (n:ℝ)*(2*(∫ r in Icc (0:ℝ) T,A r*w r))+V)) at hLim
  rw [hParabolic] at hLim
  apply hLim.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_all.mpr
    (fun i : Fin C.atlas.count => eventually_ge_atTop (C.atlas.height i)),
    eventually_ge_atTop (Real.exp (T/2)),eventually_ge_atTop (2*Real.sinh (T/2))] with Y hY hYAtlas hYexp hYscale
  rw [original_labelled_retained_abel_diagonal C f hf hEven T Y hT hSupp,
    original_compact_abel_geometric_trace C hFin f hf hfc T Y hT hY hYAtlas hYexp hYscale hSupp]
  have hh (r : ℝ) (hr : r∈Icc (0:ℝ) T) : radialKernel f r*Real.cosh (r/2)*
      (∑ k ∈ Finset.Icc 1 ⌊2*Y*Real.sinh (r/2)⌋₊,(k:ℝ)⁻¹)=A r*h Y r := by
    rw [hSame r hr.1]
    simp [G,h,harmonic_eq_sum_Icc]
  rw [setIntegral_congr_fun measurableSet_Icc hh]
  change (Measure.real μ univ-(n:ℝ)*Y⁻¹)*radialKernel f 0+
      (n:ℝ)*(2*(∫ r in Icc (0:ℝ) T,A r*(h Y r-Real.log Y)))+V=_
  rw [hSub Y (zero_le_one.trans hY),←hCentral,div_eq_mul_inv]
  ring

end WP.V5.Stage1.RegularizedHeat
