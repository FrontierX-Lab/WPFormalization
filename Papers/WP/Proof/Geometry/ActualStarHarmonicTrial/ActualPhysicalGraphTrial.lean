import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialEnergyBudget
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialCellMass

/-! Actual graph-to-surface trial for the PAPER physical trimming radius.
The same original closed differential operator receives the constructed L2
function via the previously approved form dictionary. The graph domain is
ALL original cut components, before any retained-star contraction. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open WP.V5.Task2.CriticalMoving

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

def actualPhysicalGraphTrialMap (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (b : ℝ) (hb : ∀ c ∈ F, Classes.length Gamma c < b) :
    (Components Gamma F → ℂ) →ₗ[ℂ] Lp ℂ 2 (OrbitSurface.area Gamma) :=
  actualGlobalStarTrialL2Map Gamma F hs hd hf
    (fun c => physicalTrimmingRadius (Classes.length Gamma c) b)
    (fun c => physicalTrimmingRadius_pos _ b (Classes.length_pos Gamma c.val) (hb c.val c.property))

theorem actual_physical_graph_trial_form_bound
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Gamma))
    (hf : OrbitSurface.area Gamma univ ≠ ⊤) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (a : Components Gamma F → ℂ) :
    WP.V5.DenseSpectral.ActualDualEnergy.energy Gamma hG
        (actualPhysicalGraphTrialMap Gamma F hs hd hf b hb a) ≤
      ∑ c : F, ENNReal.ofReal
        (conductance (Classes.length Gamma c.val)
          (physicalTrimmingRadius (Classes.length Gamma c) b) *
          ‖a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1) -
            a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1)‖ ^ 2) := by
  let R := fun c : F => physicalTrimmingRadius (Classes.length Gamma c) b
  have hR (c : F) : 0 < R c :=
    physicalTrimmingRadius_pos _ b (Classes.length_pos Gamma c.val) (hb c.val c.property)
  have hwidth (c : F) : R c + 1 < Real.arsinh
      (1 / Real.sinh (Classes.length Gamma c.val / 2)) :=
    physical_trimming_outer_unit_lt_standard _ b (Classes.length_pos Gamma c.val)
      (hb c.val c.property) hsmall
  let u := actualGlobalStarTrial Gamma F hs hd R a
  let hu := actualGlobalStarTrial_memLp Gamma F hs hd hf R hR a
  obtain ⟨Gx, Gy, hw, _, _⟩ := actualGlobalStarTrial_global_weak Gamma F hs hd hf R hR
    (fun c => (hwidth c).le) a
  have hbudget := actualGlobalStarTrial_energy_budget Gamma F hs hd hf R hR hwidth a Gx Gy hw
  change WP.V5.DenseSpectral.ActualDualEnergy.energy Gamma hG (hu.toLp u) ≤ _
  rw [ApprovedClassical.actual_form_dictionary Gamma hG u hu]
  have hle : weakEnergy Gamma u ≤ gradientEnergy Gamma Gx Gy := by
    unfold weakEnergy
    exact iInf_le_of_le Gx (iInf_le_of_le Gy (iInf_le_of_le hw le_rfl))
  exact hle.trans hbudget

theorem actual_physical_graph_trial_injective (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (b : ℝ) (hb0 : 0 ≤ b) (hb : ∀ c ∈ F, Classes.length Gamma c < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    Function.Injective (actualPhysicalGraphTrialMap Gamma F hs hd hf b hb) :=
  actualGlobalStarTrial_physical_L2_injective Gamma F hs hd hf b hb0 hb hsmall

theorem actual_physical_graph_trial_norm_lower (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (b : ℝ) (hb : ∀ c ∈ F, Classes.length Gamma c < b) (a : Components Gamma F → ℂ) :
    let := finite_components Gamma F hf hs hd
    let := Fintype.ofFinite (Components Gamma F)
    (∑ v : Components Gamma F, (OrbitSurface.area Gamma
      (componentImage Gamma F v ∩ actualTrimmedAmbient Gamma F b)).toReal * ‖a v‖ ^ 2) ≤
      ‖actualPhysicalGraphTrialMap Gamma F hs hd hf b hb a‖ ^ 2 :=
  actualGlobalStarTrial_trimmed_norm_lower Gamma F hs hd hf b hb a

end WP.V5.Stage1.FermiCollar
