import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspDirichletClosed
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The actual zero extension from the Dirichlet core Hilbert space to
the original surface Hilbert space, with the exact area normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.DenseCuspZero

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Spectral.RelativeGeodesic WP.V5.DenseSpectral.ActualDualEnergy

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "area" => ActualPDE.surfaceArea Γ

abbrev CoreL2 (M : Set (ActualPDE.Surface Γ)) := Lp ℂ 2 ((area).restrict (interior M))

private theorem core_indicator_memLp (M : Set (ActualPDE.Surface Γ)) (u : CoreL2 M) :
    MemLp ((interior M).indicator (u : ActualPDE.Surface Γ → ℂ)) 2 area :=
  (memLp_indicator_iff_restrict isOpen_interior.measurableSet).mpr (Lp.memLp u)

/-- The zero extension of the same original interior-area L² class.
Its norm is the exact original core mass, with no metric factor. -/
def coreZeroExtension (M : Set (ActualPDE.Surface Γ)) : CoreL2 M →ₗᵢ[ℂ] ActualOperator.H Γ where
  toFun u := (core_indicator_memLp M u).toLp _
  map_add' u v := by
    have hAdd := (ae_restrict_iff' isOpen_interior.measurableSet).mp (Lp.coeFn_add u v)
    apply Lp.ext
    filter_upwards [(core_indicator_memLp M (u+v)).coeFn_toLp,
      (core_indicator_memLp M u).coeFn_toLp, (core_indicator_memLp M v).coeFn_toLp,
      Lp.coeFn_add ((core_indicator_memLp M u).toLp _) ((core_indicator_memLp M v).toLp _),hAdd]
      with x huv hu hv hExt h
    rw [huv,hExt,Pi.add_apply,hu,hv]
    by_cases hx : x ∈ interior M
    · simp only [indicator_of_mem hx, h hx, Pi.add_apply]
    · simp only [indicator_of_notMem hx, add_zero]
  map_smul' c u := by
    have hSmul := (ae_restrict_iff' isOpen_interior.measurableSet).mp (Lp.coeFn_smul c u)
    apply Lp.ext
    filter_upwards [(core_indicator_memLp M (c • u)).coeFn_toLp,
      (core_indicator_memLp M u).coeFn_toLp,Lp.coeFn_smul c ((core_indicator_memLp M u).toLp _),hSmul]
      with x hcu hu hExt h
    rw [hcu,RingHom.id_apply,hExt,Pi.smul_apply,hu]
    by_cases hx : x ∈ interior M
    · simp only [indicator_of_mem hx, h hx, Pi.smul_apply]
    · simp only [indicator_of_notMem hx, smul_zero]
  norm_map' u := by
    change ‖(core_indicator_memLp M u).toLp ((interior M).indicator (u : ActualPDE.Surface Γ → ℂ))‖ = ‖u‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict isOpen_interior.measurableSet, Lp.norm_def]

/-- The canonical embedding acts by the original zero extension on
all representatives, including general measurable L² functions. -/
theorem coreZeroExtension_apply_ae (M : Set (ActualPDE.Surface Γ)) (u : CoreL2 M) :
    (coreZeroExtension M u : ActualPDE.Surface Γ → ℂ) =ᵐ[area]
      (interior M).indicator (u : ActualPDE.Surface Γ → ℂ) :=
  (core_indicator_memLp M u).coeFn_toLp

/-- On a representative already supported inside the core the actual
embedding recovers its ambient class exactly. -/
theorem coreZeroExtension_toLp_of_supported (M : Set (ActualPDE.Surface Γ))
    (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 area) (hR : MemLp f 2 ((area).restrict (interior M)))
    (hSupport : ∀ᵐ x ∂area, x ∉ interior M → f x = 0) :
    coreZeroExtension M (hR.toLp f) = hf.toLp f := by
  have hIn := (ae_restrict_iff' isOpen_interior.measurableSet).mp hR.coeFn_toLp
  apply Lp.ext
  filter_upwards [coreZeroExtension_apply_ae M (hR.toLp f),hf.coeFn_toLp,hIn,hSupport]
    with x h₁ h₂ hIn hOut
  rw [h₁,h₂]
  by_cases hx : x ∈ interior M
  · rw [indicator_of_mem hx,hIn hx]
  · rw [indicator_of_notMem hx,hOut hx]

/-- Smooth form-Cauchy tests on the same original core have an interior
L² limit whose genuine zero extension is in the Dirichlet form domain.
The strong ambient form limit is proved using the preceding isometry. -/
theorem original_coreDirichlet_complete_smooth_core (M : Set (ActualPDE.Surface Γ))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (F : ℕ → ActualPDE.Surface Γ → ℂ) (hF : ∀ n, ActualPDE.IsSmoothSquareIntegrable Γ (F n))
    (hCompact : ∀ n, HasCompactSupport (F n) ∧ tsupport (F n) ⊆ interior M)
    (hE : ∀ n, weakEnergy Γ (F n) < ⊤)
    (hC : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m →
      weakEnergy Γ (F n-F m) ≤ ε)
    (hMass : CauchySeq (fun n => ((hF n).2.mono_measure
        (Measure.restrict_le_self (s := interior M))).toLp (F n))) :
    ∃ u : CoreL2 M,
      Tendsto (fun n => ((hF n).2.mono_measure
        (Measure.restrict_le_self (s := interior M))).toLp (F n)) atTop (𝓝 u) ∧
      HasCoreDirichletForm M ((interior M).indicator (u : ActualPDE.Surface Γ → ℂ)) := by
  let w (n : ℕ) : CoreL2 M := ((hF n).2.mono_measure Measure.restrict_le_self).toLp (F n)
  change CauchySeq w at hMass
  obtain ⟨u, hLim⟩ := cauchySeq_tendsto_of_complete hMass
  refine ⟨u, hLim, ?_⟩
  have hExt (n : ℕ) : coreZeroExtension M (w n) = (hF n).2.toLp (F n) := by
    apply coreZeroExtension_toLp_of_supported M (F n) (hF n).2
    exact Eventually.of_forall fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx ((hCompact n).2 h))
  have hAmbient := (coreZeroExtension M).isometry.continuous.tendsto u |>.comp hLim
  change Tendsto (fun n => coreZeroExtension M (w n)) atTop (𝓝 (coreZeroExtension M u)) at hAmbient
  simp only [hExt] at hAmbient
  exact hasCoreDirichletForm_of_smooth_form_cauchy M hG _ (core_indicator_memLp M u) F hF
    hCompact hAmbient hE hC

end WP.V5.Stage1.DenseCuspZero
