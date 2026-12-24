import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspDirichletFriedrichs
import Papers.WP.Proof.Spectral.OperatorFormCore.FriedrichsRayleigh
import Papers.WP.Proof.Geometry.ActualFiniteCuspPushIn

/-! The true Dirichlet spectral bottom of the actual circumference-b/2
core used in the cutoff comparison of Appendix R. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.DenseCuspZero

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Spectral.OperatorFormCore
open WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem coreFormGraph_norm_sq (M : Set (ActualPDE.Surface Γ)) (u : closedCoreFormGraph M) :
    ‖u‖^2 = ‖coreFormProjection M u‖^2 + (actualDirichletPolarization M u u).re := by
  rw [actualDirichletPolarization_diagonal,coreFormProjection_apply]
  exact WithLp.prod_norm_sq_eq_of_L2 (u : CoreFormAmbient M)

private theorem coreFormProjection_contractive (M : Set (ActualPDE.Surface Γ)) :
    ‖coreFormProjection M‖ ≤ 1 := by
  apply (coreFormProjection M).opNorm_le_bound (by norm_num)
  intro u
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [coreFormGraph_norm_sq]
  exact le_add_of_nonneg_right ((actualDirichletPolarization_diagonal M u).symm ▸ sq_nonneg _)

private theorem inclusionRayleigh_eq_polarized (M : Set (ActualPDE.Surface Γ)) :
    inclusionRayleigh (D := closedCoreFormGraph M) (H := CoreL2 M) (coreFormProjection M) =
      polarizedCoreDirichletBottom M := by
  unfold inclusionRayleigh polarizedCoreDirichletBottom
  apply iInf_congr
  intro u
  apply iInf_congr
  intro hu
  congr 2
  rw [coreFormGraph_norm_sq,add_sub_cancel_left]

/-- The Rayleigh bottom of the actual weak zero-extension form is the
genuine real spectrum bottom of its represented Dirichlet Laplacian. -/
theorem originalCoreDirichletLaplacian_bottom (M : Set (ActualPDE.Surface Γ))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    [Nontrivial (CoreL2 M)] :
    coreDirichletBottom M =
      ENNReal.ofReal (sInf (PartialSpectral.realSpectrum (originalCoreDirichletLaplacian M hG))) := by
  rw [← polarizedCoreDirichletBottom_eq_original, ← inclusionRayleigh_eq_polarized,
    originalCoreDirichletLaplacian]
  apply inclusionOperator_rayleigh_eq_spectrumBottom
  exact coreFormProjection_contractive M

local notation "area" => ActualPDE.surfaceArea Γ

/-- The actual core L² is nonzero when the original interior has
positive finite area. -/
theorem coreL2_nontrivial_of_area (M : Set (ActualPDE.Surface Γ))
    (hPos : 0 < area (interior M)) (hFin : area (interior M) ≠ ⊤) :
    Nontrivial (CoreL2 M) := by
  let μ := (area).restrict (interior M)
  have hμ : μ univ = area (interior M) := Measure.restrict_apply_univ _
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt hFin.lt_top⟩
  let f : ActualPDE.Surface Γ → ℂ := fun _ => 1
  have h1 : MemLp f 2 μ := memLp_const (1:ℂ)
  apply nontrivial_of_ne (h1.toLp f) 0
  intro ho
  have he := l2_square_mass_eq μ h1
  rw [ho,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),ENNReal.ofReal_zero] at he
  simp [f,hμ,hPos.ne'] at he

/-- The original actual truncation has a nonzero interior Hilbert space
at every permitted depth, using the existing finite cusp push-in. -/
theorem original_coreL2_nontrivial (hFinite : OrbitSurface.area Γ univ ≠ ⊤)
    (δ : ℝ) (hδ : 0 < δ) (hSmall : δ < 1/4) :
    Nontrivial (CoreL2 (deepParabolicTruncation Γ δ)) := by
  let E := PushIn.actualCoreInteriorHomeomorph Γ hFinite δ hδ hSmall
  let x : OrbitSurface Γ := OrbitSurface.projection Γ UpperHalfPlane.I
  apply coreL2_nontrivial_of_area
  · exact isOpen_interior.measure_pos (area) ⟨(E x).val,(E x).property⟩
  · exact (measure_mono (subset_univ _)).trans_lt hFinite.lt_top |>.ne

/-- The cutoff inequality from Appendix R with the true Dirichlet
spectrum of the same original circumference-b/2 core. -/
theorem original_eta_ge_spectral_dirichlet_bottom : ∃ c : ℝ, 0 < c ∧ ∀
    {G : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry G n),
    let _ : DiscreteTopology C.lift.group := C.discrete
    let _ : IsCancelSMul C.lift.group ℍ := C.free
    OrbitSurface.area C.lift.group univ ≠ ⊤ → ∀ b : ℝ, 0 < b →
      b * Real.exp 1 < 2 * Real.sinh (1 / 4) →
    ∀ hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group),
    let M := deepParabolicTruncation C.lift.group (circumferenceDepth (b / 2))
    ENNReal.ofReal c * min 1 (ENNReal.ofReal (sInf (PartialSpectral.realSpectrum
      (originalCoreDirichletLaplacian M hG)))) ≤ eta C.atlas b := by
  obtain ⟨c,hc,hCut⟩ := original_eta_ge_smooth_dirichlet_bottom
  refine ⟨c,hc,?_⟩
  intro G n C
  dsimp only
  let := C.discrete
  let := C.free
  intro hf b hb hSmall hG
  let δ := circumferenceDepth (b / 2)
  let M := deepParabolicTruncation C.lift.group δ
  have hδ : 0 < δ := depth_pos (by positivity)
  have hQuarter : δ < 1/4 := by
    have hbExp : b ≤ b * Real.exp 1 :=
      le_mul_of_one_le_right hb.le (Real.one_le_exp (by norm_num))
    apply Real.sinh_lt_sinh.mp
    change Real.sinh (Real.arsinh ((b/2)/2)) < _
    rw [Real.sinh_arsinh]
    linarith
  let := original_coreL2_nontrivial (Γ := C.lift.group) hf δ hδ hQuarter
  change ENNReal.ofReal c * min 1 (ENNReal.ofReal (sInf
    (PartialSpectral.realSpectrum (originalCoreDirichletLaplacian M hG)))) ≤ eta C.atlas b
  rw [← originalCoreDirichletLaplacian_bottom M hG, coreDirichletBottom_eq_smoothCoreBottom]
  exact hCut C hf b hb hSmall hG

end WP.V5.Stage1.DenseCuspZero
