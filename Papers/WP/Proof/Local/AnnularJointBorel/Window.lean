import Papers.WP.Proof.Local.AnnularJointBorel.Signed

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.AnnularBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Stage1.CyclicModels WP.V5.Stage1.AnnularBound

/-- The missing source-facing W.3 measurability: SAME U_{j,L}(f), physical
L>0, any original real R and positive j, arbitrary bounded Borel test ONLY
on K_R^j. No family selector or parametric law is a hypothesis. -/
theorem measurable_hyperbolicWindowFibre (R : ℝ) (j : ℕ) (hj : 0<j)
    (f : WindowTuple R j → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ a,|f a|≤C) :
    Measurable (fun L : Ioi (0:ℝ) => hyperbolicWindowFibre L.val L.property R j f) := by
  apply measurable_hyperbolicSignedFibre R j hj (extendWindowTest f)
    (measurable_extendWindowTest f hf) (max C 0)
  intro a
  simpa only [Real.norm_eq_abs] using extendWindowTest_bound f (max C 0) (le_max_right _ _)
    (fun t => (show ‖f t‖≤C from (Real.norm_eq_abs _).symm ▸ hC t).trans (le_max_left _ _)) a

/-- ONE finite K_R precedes all physical L, orders1/2 and ALL bounded Borel
window tests. The source kernel is now genuinely Borel in L and has the
existing uniform numerical bound; cusp U remains the literal SAME constant. -/
theorem uniform_borel_small_order_window_fibres (R : ℝ) :
    ∃ K : ℝ, 0<K ∧ ∀ (j : ℕ), j=1∨j=2 →
      ∀ (f : WindowTuple R j → ℝ), Measurable f → ∀ (C : ℝ), (∀ a,|f a|≤C) →
        Measurable (fun L : Ioi (0:ℝ) => hyperbolicWindowFibre L.val L.property R j f) ∧
        |parabolicWindowFibre R j f|≤K*max C 0 ∧
        ∀ L : Ioi (0:ℝ), |hyperbolicWindowFibre L.val L.property R j f|≤K*max C 0 := by
  obtain ⟨K,hK,hBounds⟩ := uniform_small_order_window_fibres R
  refine ⟨K,hK,?_⟩
  intro j hj f hf C hC
  have hpos : 0<j := by rcases hj with rfl|rfl <;> norm_num
  refine ⟨measurable_hyperbolicWindowFibre R j hpos f hf C hC,?_,?_⟩
  · exact (hBounds 1 (by norm_num) j hj f hf C hC).1
  · intro L
    exact (hBounds L.val L.property j hj f hf C hC).2

end WP.V5.Local.AnnularBorel
