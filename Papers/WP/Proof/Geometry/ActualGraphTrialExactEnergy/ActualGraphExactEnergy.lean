import Papers.WP.Proof.Geometry.ActualGraphTrialExactEnergy.ActualGraphDisjointEnergy
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualPhysicalGraphTrial

/-! Exact global weak and SAME complete-operator form energy of the original
all-cut harmonic trial. The weak-energy infimum is identified using actual
weak-gradient uniqueness, not assigned its wanted value. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open WP.V5.Task2.CriticalMoving

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

theorem actual_whole_weak_gradient_energy_unique (u : OrbitSurface Gamma → ℂ)
    (gx gy hx hy : Plane → ℂ)
    (hw : WeakGradientOn upperPlane (planeLift Gamma u) gx gy)
    (hv : WeakGradientOn upperPlane (planeLift Gamma u) hx hy) :
    gradientEnergy Gamma gx gy = gradientEnergy Gamma hx hy := by
  have ho : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have h := weakGradientOn_unique ho hw hv
  have hX := (ae_restrict_iff' ho.measurableSet).mp h.1
  have hY := (ae_restrict_iff' ho.measurableSet).mp h.2
  have hup := upperHalfPlane_ae_of_plane_ae (hX.and hY)
  unfold gradientEnergy
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hup] with z hz
  rw [hz.1 z.im_pos, hz.2 z.im_pos]

theorem actual_whole_weak_energy_eq_gradient (u : OrbitSurface Gamma → ℂ)
    (gx gy : Plane → ℂ) (hw : WeakGradientOn upperPlane (planeLift Gamma u) gx gy) :
    weakEnergy Gamma u = gradientEnergy Gamma gx gy := by
  apply le_antisymm
  · unfold weakEnergy
    exact iInf_le_of_le gx (iInf_le_of_le gy (iInf_le_of_le hw le_rfl))
  · unfold weakEnergy
    refine le_iInf fun hx => le_iInf fun hy => le_iInf fun hv => ?_
    exact (actual_whole_weak_gradient_energy_unique Gamma u gx gy hx hy hw hv).le

variable (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

theorem actualGlobalStarTrial_gradient_energy_exact (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (R : F → ℝ) (hR : ∀ c, 0 < R c)
    (hwidth : ∀ c, R c + 1 < Real.arsinh (1 / Real.sinh (Classes.length Gamma c.val / 2)))
    (a : Components Gamma F → ℂ) (Gx Gy : Plane → ℂ)
    (hw : WeakGradientOn upperPlane
      (planeLift Gamma (actualGlobalStarTrial Gamma F hs hd R a)) Gx Gy) :
    gradientEnergy Gamma Gx Gy = ∑ c : F,
      ENNReal.ofReal (conductance (Classes.length Gamma c.val) (R c) *
        ‖a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1) -
          a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1)‖ ^ 2) :=
  le_antisymm (actualGlobalStarTrial_energy_budget Gamma F hs hd hf R hR hwidth a Gx Gy hw)
    (actualGlobalStarTrial_energy_reverse Gamma F hs hd R hR hwidth a Gx Gy hw)

theorem actual_physical_graph_trial_weak_energy_eq
    (hf : OrbitSurface.area Gamma univ ≠ ⊤) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (a : Components Gamma F → ℂ) :
    weakEnergy Gamma (actualGlobalStarTrial Gamma F hs hd
      (fun c => physicalTrimmingRadius (Classes.length Gamma c) b) a) =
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
  obtain ⟨Gx, Gy, hw, _, _⟩ := actualGlobalStarTrial_global_weak Gamma F hs hd hf R hR
    (fun c => (hwidth c).le) a
  change weakEnergy Gamma u = _
  rw [actual_whole_weak_energy_eq_gradient Gamma u Gx Gy hw]
  exact actualGlobalStarTrial_gradient_energy_exact Gamma F hs hd hf R hR hwidth a Gx Gy hw

theorem actual_physical_graph_trial_form_energy_eq
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Gamma))
    (hf : OrbitSurface.area Gamma univ ≠ ⊤) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (a : Components Gamma F → ℂ) :
    WP.V5.DenseSpectral.ActualDualEnergy.energy Gamma hG
        (actualPhysicalGraphTrialMap Gamma F hs hd hf b hb a) =
      ∑ c : F, ENNReal.ofReal
        (conductance (Classes.length Gamma c.val)
          (physicalTrimmingRadius (Classes.length Gamma c) b) *
            ‖a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1) -
              a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1)‖ ^ 2) := by
  let R := fun c : F => physicalTrimmingRadius (Classes.length Gamma c) b
  have hR (c : F) : 0 < R c :=
    physicalTrimmingRadius_pos _ b (Classes.length_pos Gamma c.val) (hb c.val c.property)
  let u := actualGlobalStarTrial Gamma F hs hd R a
  let hu := actualGlobalStarTrial_memLp Gamma F hs hd hf R hR a
  change WP.V5.DenseSpectral.ActualDualEnergy.energy Gamma hG (hu.toLp u) = _
  rw [ApprovedClassical.actual_form_dictionary Gamma hG u hu]
  exact actual_physical_graph_trial_weak_energy_eq Gamma F hs hd hf b hb hsmall a

end WP.V5.Stage1.FermiCollar
