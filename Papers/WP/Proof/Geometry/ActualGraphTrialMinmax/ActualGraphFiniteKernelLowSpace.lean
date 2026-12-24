import Papers.WP.Proof.Geometry.ActualGraphTrialMinmax.ActualGraphFullKernel

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open WP.V5.Task2.CriticalMoving

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea Gamma)]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

/-- The actual low-form space has a genuine finite-dimensional witness and
is perpendicular to the FULL SAME closed-operator kernel. Finiteness comes
from containment in the image of finite V, not from a finrank numeral. -/
theorem actual_physical_graph_full_kernel_low_rayleigh_space
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Gamma))
    (hf : OrbitSurface.area Gamma univ ≠ ⊤) (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (V : Submodule ℂ (Components Gamma F → ℂ)) [FiniteDimensional ℂ V]
    (hconst : (fun _ => (1 : ℂ)) ∈ V) (t : ℝ) (ht : 0 ≤ t) :
    let := finite_components Gamma F hf hs hd
    let := Fintype.ofFinite (Components Gamma F)
    (∀ a ∈ V,
      (∑ c : F, conductance (Classes.length Gamma c.val)
        (physicalTrimmingRadius (Classes.length Gamma c) b) *
        ‖a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1) -
          a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1)‖ ^ 2) ≤
        t * ∑ v : Components Gamma F,
          (OrbitSurface.area Gamma
            (componentImage Gamma F v ∩ actualTrimmedAmbient Gamma F b)).toReal * ‖a v‖ ^ 2) →
    ∃ W : Submodule ℂ (Lp ℂ 2 (OrbitSurface.area Gamma)),
      FiniteDimensional ℂ W ∧
      W ≤ ((ActualOperator.laplacian Gamma hG).ker)ᗮ ∧
      Module.finrank ℂ W + 1 = Module.finrank ℂ V ∧
      ∀ u ∈ W, WP.V5.DenseSpectral.ActualDualEnergy.energy Gamma hG u ≤
        ENNReal.ofReal (t * ‖u‖ ^ 2) := by
  classical
  let := finite_components Gamma F hf hs hd
  let := Fintype.ofFinite (Components Gamma F)
  dsimp only
  intro hV
  obtain ⟨W, horth, hdim, hsource⟩ := actual_physical_graph_orthogonal_trial Gamma F hs hd
    hG hf b hb0 hb hsmall V hconst
  let T := actualPhysicalGraphTrialMap Gamma F hs hd hf b hb
  have hmap : W ≤ V.map T := by
    intro u hu
    obtain ⟨a, ha, he, _⟩ := hsource u hu
    exact Submodule.mem_map.mpr ⟨a, ha, he⟩
  let : FiniteDimensional ℂ (V.map T) := inferInstance
  let : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hmap
  have hfull : W ≤ ((ActualOperator.laplacian Gamma hG).ker)ᗮ := by
    rw [← actual_physical_graph_unit_span_eq_full_kernel Gamma F hs hd hG hf b hb]
    exact horth
  refine ⟨W, inferInstance, hfull, hdim, ?_⟩
  intro u hu
  obtain ⟨a, ha, he, hE⟩ := hsource u hu
  have hq (c : F) : 0 ≤ conductance (Classes.length Gamma c.val)
      (physicalTrimmingRadius (Classes.length Gamma c) b) *
      ‖a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1) -
        a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1)‖ ^ 2 := by
    apply mul_nonneg _ (sq_nonneg _)
    exact (div_pos (Classes.length_pos Gamma c.val) (fullResistance_pos _
      (physicalTrimmingRadius_pos _ b (Classes.length_pos Gamma c.val)
        (hb c.val c.property)))).le
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => hq c)] at hE
  have hn := actual_physical_graph_trial_norm_lower Gamma F hs hd hf b hb a
  have hreal := (hV a ha).trans (mul_le_mul_of_nonneg_left hn ht)
  rw [he] at hreal
  exact hE.trans (ENNReal.ofReal_le_ofReal hreal)

end WP.V5.Stage1.FermiCollar
