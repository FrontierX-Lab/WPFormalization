import Papers.WP.Proof.Local.AnnularJointBorel.GroupFamily
import Papers.WP.Proof.Local.AnnularJointBorel.Nonnegative
import Papers.WP.Proof.Local.AnnularFibreBounds.Window

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.AnnularBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.FixedTuple WP.V5.Local.CarrierIntegrability
open WP.V5.Stage1.CyclicModels WP.V5.Stage1.CyclicUnfold WP.V5.Stage1.AnnularBound

theorem measurable_hyperbolicNNFibre (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun L : Ioi (0:ℝ) => hyperbolicNNFibre L.val L.property R j f) :=
  (measurable_fullNNFibre R j f hf).comp measurable_hyperbolicModel

/-- This real integral is identified with its GENUINE finite positive and
negative parts. The old absolute fibre estimate discharges finiteness;
no Bochner default value or finite complete-cover coarea is used. -/
theorem hyperbolicSignedFibre_eq_parts (L : ℝ) (hL : 0<L) (R : ℝ) (hR : 0≤R)
    (j : ℕ) (hj : 0<j) (f : (Fin j → PSL2) → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ a,|f a|≤C) :
    hyperbolicSignedFibre L hL R j f=
      (hyperbolicNNFibre L hL R j (fun a => ENNReal.ofReal (f a))).toReal-
      (hyperbolicNNFibre L hL R j (fun a => ENNReal.ofReal (-f a))).toReal := by
  have hNN := hyperbolic_NN_fibre_bound L hL R hR j hj (fun a => ENNReal.ofReal |f a|)
    hf.abs.ennreal_ofReal (ENNReal.ofReal C) (fun a => ENNReal.ofReal_le_ofReal (hC a))
  have hfin : (2:ℝ≥0∞)*ENNReal.ofReal C*ENNReal.ofReal (4*Real.sinh (R/2))≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  exact (signed_integral_parts (hyperbolicModel L hL) R j univ (univ_tuple_invariant _ j)
    f hf (frameMeasure _) (ne_top_of_le_ne_top hfin hNN)).2

/-- Joint physical-waist Borelness of the ORIGINAL standard cylinder fibre,
for every real radius and every positive order. Original signed tests are
arbitrary bounded Borel functions; the complete quotient can have infinite area. -/
theorem measurable_hyperbolicSignedFibre (R : ℝ) (j : ℕ) (hj : 0<j)
    (f : (Fin j → PSL2) → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ a,|f a|≤C) :
    Measurable (fun L : Ioi (0:ℝ) => hyperbolicSignedFibre L.val L.property R j f) := by
  by_cases hR : 0≤R
  · have hm := ((measurable_hyperbolicNNFibre R j _ hf.ennreal_ofReal).ennreal_toReal).sub
      ((measurable_hyperbolicNNFibre R j _ hf.neg.ennreal_ofReal).ennreal_toReal)
    convert hm using 1
    funext L
    exact hyperbolicSignedFibre_eq_parts L.val L.property R hR j hj f hf C hC
  · have hz : (fun L : Ioi (0:ℝ) => hyperbolicSignedFibre L.val L.property R j f)=fun _ => 0 := by
      funext L
      unfold hyperbolicSignedFibre
      simp_rw [negative_window_signed_sum _ R (lt_of_not_ge hR) j hj]
      exact integral_zero _ _
    rw [hz]
    exact measurable_const

end WP.V5.Local.AnnularBorel
