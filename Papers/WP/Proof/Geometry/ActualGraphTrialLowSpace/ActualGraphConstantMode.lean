import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualPhysicalGraphTrial
import Papers.WP.Proof.Geometry.ActualCompleteFiniteType

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

/-- The literal constant is preserved as an actual L2 equivalence class,
including the original cut traces, before taking any orthogonal complement. -/
theorem actual_physical_graph_trial_constant_ae (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (b : ℝ) (hb : ∀ c ∈ F, Classes.length Gamma c < b) (p : ℂ) :
    (actualPhysicalGraphTrialMap Gamma F hs hd hf b hb (fun _ => p) :
      OrbitSurface Gamma → ℂ) =ᵐ[OrbitSurface.area Gamma] (fun _ => p) := by
  let R := fun c : F => physicalTrimmingRadius (Classes.length Gamma c) b
  let hR := fun c : F =>
    physicalTrimmingRadius_pos _ b (Classes.length_pos Gamma c.val) (hb c.val c.property)
  let u := actualGlobalStarTrial Gamma F hs hd R (fun _ => p)
  let hu := actualGlobalStarTrial_memLp Gamma F hs hd hf R hR (fun _ => p)
  change (hu.toLp u : OrbitSurface Gamma → ℂ) =ᵐ[OrbitSurface.area Gamma] (fun _ => p)
  exact hu.coeFn_toLp.trans (Filter.Eventually.of_forall
    (congrFun (actualGlobalStarTrial_constant Gamma F hs hd R p)))

theorem actual_physical_graph_trial_one_ne_zero (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (b : ℝ) (hb : ∀ c ∈ F, Classes.length Gamma c < b) :
    actualPhysicalGraphTrialMap Gamma F hs hd hf b hb (fun _ => 1) ≠ 0 := by
  intro hz
  have ha := actual_physical_graph_trial_constant_ae Gamma F hs hd hf b hb 1
  have hzero : (0 : Lp ℂ 2 (OrbitSurface.area Gamma)) =ᵐ[OrbitSurface.area Gamma]
      (fun _ => 0) := Lp.coeFn_zero ℂ 2 (OrbitSurface.area Gamma)
  have hfalse : ∀ᵐ x : OrbitSurface Gamma ∂OrbitSurface.area Gamma, False := by
    filter_upwards [ha, hzero] with x hx h0
    rw [hz] at hx
    exact zero_ne_one (h0.symm.trans hx)
  have hmu : OrbitSurface.area Gamma univ = 0 := by
    simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using hfalse
  exact (CompleteFiniteType.actual_area_positive Gamma).ne' hmu

end WP.V5.Stage1.FermiCollar
