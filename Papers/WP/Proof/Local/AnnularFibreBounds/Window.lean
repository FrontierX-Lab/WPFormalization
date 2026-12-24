import Papers.WP.Proof.Local.AnnularFibreBounds.Bounds
import Papers.WP.Proof.Local.PositiveTupleExpansion.NegativeRadius
import Papers.WP.Proof.Local.PositiveTupleExpansion.Vanishing

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical
namespace WP.V5.Stage1.AnnularBound
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.CarrierIntegrability
open WP.V5.Stage1.CyclicModels WP.V5.Stage1.CyclicUnfold

/-- The source's arbitrary bounded Borel test is defined ONLY on K_R^j. -/
def parabolicWindowFibre (R : ℝ) (j : ℕ) (f : WindowTuple R j→ℝ) : ℝ:=
  parabolicSignedFibre R j (extendWindowTest f)

def hyperbolicWindowFibre (L : ℝ) (hL : 0<L) (R : ℝ) (j : ℕ) (f : WindowTuple R j→ℝ) : ℝ:=
  hyperbolicSignedFibre L hL R j (extendWindowTest f)

/-- The actual complete cyclic fibres are genuinely Bochner integrable,
not default values of a nonintegrable integral. Finite root area supplies
this conclusion despite infinite total coarea of the model surfaces. -/
theorem universal_window_fibres_integrable (L : ℝ) (hL : 0<L) (R : ℝ) (hR : 0≤R)
    (j : ℕ) (hj : 0<j) (f : WindowTuple R j→ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ a,|f a|≤C) :
    Integrable (signedQuotientTupleSum parabolicModel R j univ (univ_tuple_invariant _ j)
      (extendWindowTest f)) (frameMeasure parabolicModel) ∧
    Integrable (signedQuotientTupleSum (hyperbolicModel L hL) R j univ (univ_tuple_invariant _ j)
      (extendWindowTest f)) (frameMeasure (hyperbolicModel L hL)) := by
  have hb : ∀ a,|extendWindowTest f a| ≤ max C 0 := by
    intro a
    simpa only [Real.norm_eq_abs] using extendWindowTest_bound f (max C 0) (le_max_right C 0)
      (fun t=>(show ‖f t‖≤C from (Real.norm_eq_abs _).symm ▸ hC t).trans (le_max_left C 0)) a
  have hme:=measurable_extendWindowTest f hf
  have hTop (q : ℝ) : (2:ℝ≥0∞)*ENNReal.ofReal (max C 0)*ENNReal.ofReal q≠⊤:=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ((by norm_num : (2:ℝ≥0∞)≠⊤)) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hp:=parabolic_NN_fibre_bound R hR j hj (fun a=>ENNReal.ofReal |extendWindowTest f a|)
    hme.abs.ennreal_ofReal (ENNReal.ofReal (max C 0)) (fun a=>ENNReal.ofReal_le_ofReal (hb a))
  have hh:=hyperbolic_NN_fibre_bound L hL R hR j hj (fun a=>ENNReal.ofReal |extendWindowTest f a|)
    hme.abs.ennreal_ofReal (ENNReal.ofReal (max C 0)) (fun a=>ENNReal.ofReal_le_ofReal (hb a))
  exact ⟨(signed_integral_parts parabolicModel R j univ (univ_tuple_invariant _ j)
      (extendWindowTest f) hme _ (ne_top_of_le_ne_top (hTop _) hp)).1,
    (signed_integral_parts (hyperbolicModel L hL) R j univ (univ_tuple_invariant _ j)
      (extendWindowTest f) hme _ (ne_top_of_le_ne_top (hTop _) hh)).1⟩

/-- The source W.3 uniform small-order cyclic bound. ONE positive finite
constant depends ONLY on the real radius, before every physical L>0,
order1/2 and bounded Borel WINDOW test. Negative R is truly empty, not a
weakened radius hypothesis. The exact root areas are proved separately. -/
theorem uniform_small_order_window_fibres (R : ℝ) :
    ∃ K : ℝ,0<K ∧ ∀ (L : ℝ) (hL : 0<L) (j : ℕ),j=1∨j=2→
      ∀ f : WindowTuple R j→ℝ,Measurable f→∀ C : ℝ,(∀ a,|f a|≤C)→
      |parabolicWindowFibre R j f|≤K*max C 0 ∧
      |hyperbolicWindowFibre L hL R j f|≤K*max C 0 := by
  let K:=1+16*Real.sinh (max R 0/2)
  have hS0 : 0≤Real.sinh (max R 0/2):=Real.sinh_nonneg_iff.mpr (by positivity)
  refine ⟨K,by dsimp [K];positivity,?_⟩
  intro L hL j hj f hf C hC
  have hC0 : 0 ≤ max C 0:=le_max_right _ _
  have hbe : ∀ a,|extendWindowTest f a| ≤ max C 0 := by
    intro a
    simpa only [Real.norm_eq_abs] using extendWindowTest_bound f (max C 0) hC0
      (fun t=>(show ‖f t‖≤C from (Real.norm_eq_abs _).symm ▸ hC t).trans (le_max_left C 0)) a
  have hje : 0<j:=by rcases hj with rfl|rfl <;>norm_num
  by_cases hR : 0≤R
  · have hp:=parabolic_signed_fibre_bound R hR j hje (extendWindowTest f)
      (measurable_extendWindowTest f hf) (max C 0) hbe
    have hh:=hyperbolic_signed_fibre_bound L hL R hR j hje (extendWindowTest f)
      (measurable_extendWindowTest f hf) (max C 0) hbe
    have hS : 0≤Real.sinh (R/2):=Real.sinh_nonneg_iff.mpr (by linarith)
    change |parabolicSignedFibre R j (extendWindowTest f)|≤K*max C 0 ∧
      |hyperbolicSignedFibre L hL R j (extendWindowTest f)|≤K*max C 0
    dsimp [K]
    rw [max_eq_left hR]
    constructor <;>nlinarith [mul_nonneg hC0 hS]
  · have hn : R<0:=lt_of_not_ge hR
    have hp : parabolicWindowFibre R j f=0 := by
      unfold parabolicWindowFibre parabolicSignedFibre
      simp_rw [negative_window_signed_sum _ R hn j hje]
      exact integral_zero _ _
    have hh : hyperbolicWindowFibre L hL R j f=0 := by
      unfold hyperbolicWindowFibre hyperbolicSignedFibre
      simp_rw [negative_window_signed_sum _ R hn j hje]
      exact integral_zero _ _
    rw [hp,hh]
    exact ⟨by simpa only [abs_zero] using mul_nonneg (by dsimp [K];positivity) hC0,
      by simpa only [abs_zero] using mul_nonneg (by dsimp [K];positivity) hC0⟩

theorem window_fibres_vanish_above_two (L : ℝ) (hL : 0<L) (R : ℝ) (j : ℕ) (hj : 2<j)
    (f : WindowTuple R j→ℝ) :
    parabolicWindowFibre R j f=0 ∧ hyperbolicWindowFibre L hL R j f=0 :=
  universal_fibres_vanish L hL R j hj (extendWindowTest f)

end WP.V5.Stage1.AnnularBound
