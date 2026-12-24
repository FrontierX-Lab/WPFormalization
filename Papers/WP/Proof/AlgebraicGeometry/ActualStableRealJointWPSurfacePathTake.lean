import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathCoeff

/-! Chart pullbacks of continuous coefficients along measurable pieces. -/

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

variable {S : Set ℂ} (d : C(↥S, ℂ)) (g : C(↥S, K))

open scoped Classical in
def takePatch (v : C(K, ℂ)) (z : ℂ) : ℂ :=
  if h : z ∈ S then (conj (d ⟨z,h⟩) / d ⟨z,h⟩) * v (g ⟨z,h⟩) else 0

theorem take_bound (v : C(K, ℂ)) (z : ℂ) : ‖takePatch d g v z‖ ≤ ‖v‖ := by
  unfold takePatch
  split
  · rename_i h
    by_cases e : d ⟨z,h⟩ = 0
    · simp [e]
    rw [norm_mul,norm_div,RCLike.norm_conj,div_self (norm_ne_zero_iff.mpr e),one_mul]
    exact v.norm_coe_le_norm _
  simp

theorem take_mem (hs : MeasurableSet S) (v : C(K, ℂ)) :
    MemLp (takePatch d g v) ∞ volume := by
  apply memLp_top_of_bound _ _ (Eventually.of_forall (take_bound d g v))
  apply Measurable.aestronglyMeasurable
  classical
  have hm : Measurable (fun z : S => (conj (d z) / d z) * v (g z)) :=
    ((continuous_star.comp d.continuous).measurable.div d.continuous.measurable).mul
      (v.continuous.comp g.continuous).measurable
  exact hm.dite (measurable_const (a := (0 : ℂ))) hs

variable (hs : MeasurableSet S)

def taken (v : C(K, ℂ)) := (take_mem d g hs v).toLp _

theorem taken_ae (v : C(K, ℂ)) : taken d g hs v =ᵐ[volume] takePatch d g v :=
  (take_mem d g hs v).coeFn_toLp

end WP.Analysis.PlanarRegularity.Beltrami
