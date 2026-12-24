import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathTake

/-! The coefficient pullback is a contraction for the essential supremum norm. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

open scoped ComplexConjugate
open MeasureTheory

variable {S : Set ℂ} (d : C(↥S, ℂ)) (g : C(↥S, K)) (hs : MeasurableSet S)

def pullLinear : C(K, ℂ) →ₗ[ℂ] Coeff where
  toFun := taken d g hs
  map_add' u v := by
    apply Lp.ext
    filter_upwards [taken_ae d g hs (u + v),taken_ae d g hs u,taken_ae d g hs v,
      Lp.coeFn_add (taken d g hs u) (taken d g hs v)] with z h h₁ h₂ h₃
    rw [h,h₃,Pi.add_apply,h₁,h₂]
    by_cases e : z ∈ S <;> simp [takePatch,e,mul_add]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [taken_ae d g hs (c • v),taken_ae d g hs v,Lp.coeFn_smul c (taken d g hs v)]
      with z h h₁ h₂
    change taken d g hs (c • v) z = (c • taken d g hs v) z
    rw [h,h₂,Pi.smul_apply,h₁]
    by_cases e : z ∈ S <;> simp [takePatch,e,mul_left_comm]

def pullCoefficient : C(K, ℂ) →L[ℂ] Coeff :=
  (pullLinear d g hs).mkContinuous 1 fun v => by
    rw [one_mul]
    change ‖(take_mem d g hs v).toLp _‖ ≤ _
    rw [Lp.norm_toLp, eLpNorm_exponent_top (take_mem d g hs v).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (take_bound d g v)))).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg v))

theorem pull_ae (v : C(K, ℂ)) :
    pullCoefficient d g hs v =ᵐ[volume] takePatch d g v := taken_ae d g hs v

end WP.Analysis.PlanarRegularity.Beltrami
