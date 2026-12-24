import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelMassDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The physical funnel contribution to the original end mass bound (K.21). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The literal mass of a full embedded funnel end is bounded by its
physical boundary angular mass with sharp factor (2k)⁻¹. -/
theorem actual_funnel_end_mass_le_boundary_of_injective_cell
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1 / 4 - k ^ 2) u) (gamma : Γ)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|) (a : ℝ)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (gamma : SL(2, ℝ)) hgamma).symm '' (Ioi a ×ˢ Ico (0 : ℝ) 1))) :
    let s := translationLength (gamma : SL(2, ℝ))
    let e := (axialFermiChart (gamma : SL(2, ℝ)) hgamma).symm
    let v := complexConjugatedFermiPullback Γ u (conjugator gamma hgamma) s
    (∫ z in (OrbitSurface.projection Γ '' (e '' (Ioi a ×ˢ Ico (0 : ℝ) 1))),
      ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) ≤
      ((s * Real.cosh a) * ∫ θ in Ico (0 : ℝ) 1, ‖v (a,θ)‖ ^ 2)/(2*k) := by
  dsimp only
  let s := translationLength (gamma : SL(2, ℝ))
  let v := complexConjugatedFermiPullback Γ u (conjugator gamma hgamma) s
  let w (r : ℝ) := s*Real.cosh r
  let M (r : ℝ) := w r * ∫ θ in Ico (0 : ℝ) 1, ‖v (r,θ)‖ ^ 2
  let D (m : ℤ) (r : ℝ) := ‖Real.sqrt (w r) • actualRadialCoefficient v m r‖ ^ 2
  have hs : 0 < s := translationLength_pos _ hgamma
  have hv := (actual_fermi_pullback_contDiff Γ u _ hu (conjugator gamma hgamma) s hs).continuous
  have hSums (r : ℝ) : HasSum (fun m => D m r) (M r) :=
    conjugated_angular_mass_parseval s hs v hv r
  have hComp (r : ℝ) (hr : a ≤ r) : M r ≤ Real.exp (-2*k*(r-a))*M a := by
    have hSum := (hSums a).mul_left (Real.exp (-2*k*(r-a)))
    rw [←(hSums r).tsum_eq,←hSum.tsum_eq]
    refine (hSums r).summable.tsum_le_tsum (fun m => ?_) hSum.summable
    have hr' : 0≤r-a := sub_nonneg.mpr hr
    have hMode := (actual_eigenfunction_mode_halfLine_of_injective_cell Γ u k hk hu gamma hgamma m a hinj).2.2
      a le_rfl (r-a) hr'
    rw [show a+(r-a)=r by ring] at hMode
    have hE : Real.exp (-k*(r-a))^2=Real.exp (-2*k*(r-a)) := by
      rw [pow_two,←Real.exp_add]
      congr 1
      ring
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hMode 2
    exact hSq.trans_eq (by rw [mul_pow,hE])
  obtain ⟨hW,he⟩ := actual_Fermi_cell_square_mass Γ u _ hu gamma hgamma a hinj
  have hf := hW.integral_prod_left
  simp_rw [integral_const_mul] at hf
  have hInt : IntegrableOn M (Ioi a) := hf
  rw [←he,integral_prod _ hW]
  simp_rw [integral_const_mul]
  change (∫ r in Ioi a, M r) ≤ M a/(2*k)
  have hRate : -2*k<0 := by linarith
  have heq (r : ℝ) : Real.exp (-2*k*(r-a))*M a =
      (Real.exp (2*k*a)*M a)*Real.exp ((-2*k)*r) := by
    rw [show -2*k*(r-a)=(2*k*a)+((-2*k)*r) by ring,Real.exp_add]
    ring
  calc
    _ ≤ ∫ r in Ioi a, (Real.exp (2*k*a)*M a)*Real.exp ((-2*k)*r) := by
      apply integral_mono_ae hInt ((integrableOn_exp_mul_Ioi hRate a).const_mul _)
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with r hr
      rw [←heq]
      exact hComp r hr.le
    _ = _ := by
      rw [integral_const_mul,integral_exp_mul_Ioi hRate a,show (-2*k)*a=-(2*k*a) by ring,Real.exp_neg]
      field_simp [hk.ne',(Real.exp_pos (2*k*a)).ne']

end WP.V5.Spectral.FunnelModes
