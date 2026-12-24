import Papers.WP.Proof.Geometry.ActualGraphTrialLowSpace.ActualGraphConstantMode

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
namespace WP.V5.Stage1.FermiCollar

/-- A genuine codimension-one image, using the actual preserved nonzero
constant. This lemma does not identify the FULL kernel of any operator. -/
lemma finite_trial_constant_orthogonal_image
    {E H : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : E →ₗ[ℂ] H) (hT : Function.Injective T)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V]
    (w : E) (hw : w ∈ V) (hTw : T w ≠ 0) :
    ∃ W : Submodule ℂ H, W ≤ (ℂ ∙ T w)ᗮ ∧
      Module.finrank ℂ W + 1 = Module.finrank ℂ V ∧ W ≤ V.map T := by
  let L : V →ₗ[ℂ] H := T.comp V.subtype
  let phi : Module.Dual ℂ V := (innerₛₗ ℂ (T w)).comp L
  have hphi : phi ≠ 0 := by
    intro he
    have hz : phi ⟨w, hw⟩ = 0 := congrArg (fun f : Module.Dual ℂ V => f ⟨w, hw⟩) he
    exact (inner_self_ne_zero.mpr hTw) hz
  let J : LinearMap.ker phi →ₗ[ℂ] H := L.comp (LinearMap.ker phi).subtype
  have hJ : Function.Injective J := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact hT he
  refine ⟨LinearMap.range J, ?_, ?_, ?_⟩
  · rintro u ⟨x, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    exact x.property
  · rw [LinearMap.finrank_range_of_inj hJ]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero hphi
  · rintro u ⟨x, rfl⟩
    exact Submodule.mem_map.mpr ⟨x.val.val, x.val.property, rfl⟩

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open WP.V5.Task2.CriticalMoving

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

/-- The actual ALL-cut map produces an ambient constant-perpendicular trial
space of the correct dimension. All original conductances and the complete
closed-graph form are kept. A whole-kernel classification is not assumed. -/
theorem actual_physical_graph_orthogonal_trial
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Gamma))
    (hf : OrbitSurface.area Gamma univ ≠ ⊤) (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (V : Submodule ℂ (Components Gamma F → ℂ)) [FiniteDimensional ℂ V]
    (hconst : (fun _ => (1 : ℂ)) ∈ V) :
    ∃ W : Submodule ℂ (Lp ℂ 2 (OrbitSurface.area Gamma)),
      W ≤ (ℂ ∙ actualPhysicalGraphTrialMap Gamma F hs hd hf b hb (fun _ => 1))ᗮ ∧
      Module.finrank ℂ W + 1 = Module.finrank ℂ V ∧
      ∀ u ∈ W, ∃ a ∈ V, actualPhysicalGraphTrialMap Gamma F hs hd hf b hb a = u ∧
        WP.V5.DenseSpectral.ActualDualEnergy.energy Gamma hG u ≤
          ∑ c : F, ENNReal.ofReal
            (conductance (Classes.length Gamma c.val)
              (physicalTrimmingRadius (Classes.length Gamma c) b) *
              ‖a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1) -
                a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1)‖ ^ 2) := by
  let T := actualPhysicalGraphTrialMap Gamma F hs hd hf b hb
  have hT : Function.Injective T :=
    actual_physical_graph_trial_injective Gamma F hs hd hf b hb0 hb hsmall
  have h1 : T (fun _ => 1) ≠ 0 :=
    actual_physical_graph_trial_one_ne_zero Gamma F hs hd hf b hb
  obtain ⟨W, horth, hdim, hmap⟩ := finite_trial_constant_orthogonal_image T hT V
    (fun _ => 1) hconst h1
  refine ⟨W, horth, hdim, ?_⟩
  intro u hu
  obtain ⟨a, ha, he⟩ := Submodule.mem_map.mp (hmap hu)
  refine ⟨a, ha, he, ?_⟩
  rw [← he]
  exact actual_physical_graph_trial_form_bound Gamma F hs hd hG hf b hb hsmall a

end WP.V5.Stage1.FermiCollar
