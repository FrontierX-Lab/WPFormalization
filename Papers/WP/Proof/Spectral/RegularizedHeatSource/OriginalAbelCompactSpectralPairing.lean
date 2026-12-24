import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelFunctionalCalculus
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelMultiplierSymbol
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalPointAtomsBasis
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The literal compact source Abel pairing has both the fixed original
point expansion and the actual critical-line Eisenstein term. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

open Set MeasureTheory Filter
open scoped CStarAlgebra MatrixGroups UpperHalfPlane InnerProductSpace ENNReal Topology

namespace WP.V5.Stage1.RegularizedHeat

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Local WP.V5.Local.Representation WP.V5.AmbientSpectral
open WP.V5.Spectral.HuangContinuous WP.V5.Spectral.DetectorProof
open WP.V5.Spectral.OperatorFormCore WP.V5.Spectral.ActualSmoothL2
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open ActualOperator PartialSpectral

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hG : GraphSingleValued (closedDifferentialGraph l.group))
  (C : Cusps.CuspAtlas l.group)

local notation "D" => l.group
local notation "Q" => ActualPDE.Surface D
local notation "V" => ActualPDE.L2Space D
local notation "μ" => ActualPDE.surfaceArea D
local notation "A" => laplacian D hG

variable [hFinite : IsFiniteMeasure (ActualPDE.surfaceArea l.group)]
include hFinite

/-- For any compact smooth original source the same named spectral
coefficients give the exact quadratic pairing of the compact Abel kernel. -/
theorem original_compact_abel_spectral_pairing
    (E : Fin C.count→ℂ→Q→ℂ) (hE : EisensteinIdentification D C E)
    (f : ℝ→ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hEven : Function.Even f) {T : ℝ} (hT : 0≤T) (hfT : ∀ x>T, f x=0)
    (q : ℝ→ℝ) (hq : Measurable q) (M : ℝ) (hM : ∀ x, ‖q x‖≤M)
    (hqf : ∀ x≥0, q x=originalAbelEnergyMultiplier f x)
    (g : Q→ℂ) (hg : ActualPDE.IsSmoothSquareIntegrable D g) (hgc : HasCompactSupport g) :
    let v := hg.2.toLp g
    let mass (z : OriginalPointMode D hG) := ‖⟪originalPointModeVector D hG z,v⟫_ℂ‖^2
    let P (r : ℝ) := originalCompactEisensteinParameterMass D C E g r/(4*Real.pi)
    let m := (volume : Measure ℝ).withDensity (fun r => ENNReal.ofReal (P r))
    let n := Measure.sum (fun z : OriginalPointMode D hG =>
      ENNReal.ofReal (mass z) • Measure.dirac z.1.val)
    IsFiniteMeasure (Measure.map criticalSpectralEnergy m+n) ∧
    (∫ x : Q, inner ℂ (g x) (∫ y : Q, (orbitAbelKernel D f x y:ℂ)*g y ∂μ) ∂μ).re =
      (∑' z : OriginalPointMode D hG, q z.1.val*mass z)+
      (1/(4*Real.pi))*∫ r : ℝ, q (criticalSpectralEnergy r)*originalCompactEisensteinParameterMass D C E g r := by
  intro v mass P m n
  let _ : Countable (OriginalPointMode D hG) := original_point_mode_countable D hG
  have hArea : μ univ≠⊤ := measure_ne_top _ _
  have hClosed : (A).IsClosed := by
    change IsClosed (((A).graph : Submodule ℂ (V×V)) : Set (V×V))
    rw [laplacian_graph]
    exact isClosed_closure
  obtain ⟨R,hShift,hInv,hR,hRS⟩ := nonnegative_selfAdjoint_graph_shiftedInverse A
    (laplacian_selfAdjoint D hG) hClosed (laplacian_nonnegative D hG)
  let k := originalAbelResolventSymbol f
  have hk : Continuous k := originalAbelResolventSymbol_continuous f hf.continuous hfc
  let m₀ := originalAbelEnergyMultiplier f
  have hm₀ : Continuous m₀ := originalAbelEnergyMultiplier_continuous f hf.continuous hfc
  have hmk (x : ℝ) (hx : 0<x) : k x=m₀ (x⁻¹-1) := ite_eq_left hx
  have hgC : Continuous g := original_smooth_continuous D g hg
  have hgB : ∃ B : ℝ, ∀ x, ‖g x‖≤B := by
    obtain ⟨B,hB⟩ := (show IsCompact (tsupport g) from hgc).exists_bound_of_continuousOn hgC.continuousOn
    refine ⟨max B 0,fun x => ?_⟩
    by_cases hx : x∈tsupport g
    · exact (hB x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
      exact le_max_right _ _
  obtain ⟨B₀,hB₀⟩ := hgB
  have hK := original_abel_pairing_eq_shifted_cfc Γ l hG R hR hRS hShift hInv
    f hf hfc hEven hT hfT m₀ hm₀ (fun _ => rfl) k hk hmk g g hgC hgC B₀ B₀ hB₀ hB₀ hg.2 hg.2
  obtain ⟨ν,B,w,hν,_,_,hRes,_,hD⟩ :=
    exists_original_compact_full_line_plancherel_measure D C hG hArea E hE g hg hgc
  let _ : IsFiniteMeasure ν := hν
  have hFix : ν=Measure.map criticalSpectralEnergy m+n :=
    original_scalar_atoms_eq_point_basis D hG R hR hShift hInv hRS v ν hRes
      (fun r => ENNReal.ofReal (P r)) B (fun x => ENNReal.ofReal (‖w x‖^2)) hD
  have hBundled (t : spectrum ℝ R) (ht : t.val≠0) : k t = q (realSpectralEnergy t) := by
    have hp : 0<t.val := lt_of_le_of_ne (hRS t.property).1 ht.symm
    have hEn : 0≤t.val⁻¹-1 := sub_nonneg.mpr ((one_le_inv₀ hp).mpr (hRS t.property).2)
    exact (hmk t hp).trans (hqf _ hEn).symm
  have hBundled₀ (t : spectrum ℝ R) (ht : t.val=0) : k t=0 := by
    simp [k,originalAbelResolventSymbol,ht]
  let K : C(spectrum ℝ R,ℝ) := ⟨fun t => k t,hk.comp continuous_subtype_val⟩
  have hMeasure := diagonal_energy_spectral_multiplier_of_stieltjes A R hR hShift
    (actual_laplacian_has_nonreal_resolvent D hG) v ν hRes q hq K hBundled hBundled₀
  rw [←darbouxRealCfc_eq_cfcHom k R hR hk,hK] at hMeasure
  have hInt : Integrable q ν :=
    (integrable_const M).mono' hq.aestronglyMeasurable (ae_of_all _ hM)
  rw [hFix] at hInt hMeasure
  refine ⟨hFix ▸ hν,?_⟩
  have hP (r : ℝ) : 0≤P r := div_nonneg
    (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (by positivity)
  have hPm : Measurable P :=
    ((original_compact_Eisenstein_parameter_mass_regular D C hG hArea E hE g hg hgc).1.div_const _).measurable
  have hEnergy : Measurable criticalSpectralEnergy :=
    (continuous_const.add (continuous_id.pow 2) : Continuous (fun r : ℝ => 1/4+r^2)).measurable
  rw [hMeasure,integral_add_measure hInt.left_of_add_measure hInt.right_of_add_measure,
    integral_map hEnergy.aemeasurable hq.aestronglyMeasurable]
  change (∫ r, q (criticalSpectralEnergy r) ∂(volume : Measure ℝ).withDensity
    (fun r => ENNReal.ofReal (P r))) + (∫ t,q t ∂n)=_
  rw [integral_withDensity_eq_integral_toReal_smul hPm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    show (∫ t,q t ∂n)=(∑' x : OriginalPointMode D hG, q x.1.val*mass x) from by
      unfold n mass
      rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
      simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]]
  rw [add_comm]
  congr 1
  simp_rw [ENNReal.toReal_ofReal (hP _),smul_eq_mul]
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun r => by dsimp [P]; ring

end WP.V5.Stage1.RegularizedHeat
