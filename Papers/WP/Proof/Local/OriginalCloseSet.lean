import Papers.WP.Proof.Local.OriginalTurnApprox
import Papers.WP.Proof.Local.OriginalMarkedPair

/-! A measurable good set for the retained child's own interpolation errors at each size. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common VertexRoot CyclicReroot FiniteForestCoding WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open OrdinaryOffspring.MarkedSpatialShape
open StarFactor ChildLaw NativeLawClosure

def goodChild (v : ℝ) : Set FiniteTree :=
  {t | t ∉ toMeasurable (conditionedChild t.1.numLeaves) {u | ¬ signedClose v u}}

theorem measurableSet_goodChild (v : ℝ) : MeasurableSet (goodChild v) := by
  have h : goodChild v = ⋃ m : ℕ, {t : FiniteTree | t.1.numLeaves = m} ∩
      (toMeasurable (conditionedChild m) {u | ¬ signedClose v u})ᶜ := by
    ext t
    simp [goodChild]
  rw [h]
  exact MeasurableSet.iUnion fun m => (measurableSet_childSize m).inter
    (measurableSet_toMeasurable _ _).compl

theorem goodChild_close {v : ℝ} {t : FiniteTree} (ht : t ∈ goodChild v) : signedClose v t := by
  by_contra h
  exact ht (subset_toMeasurable _ _ h)

theorem goodChild_high {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) :
    ∀ᶠ m in atTop, ENNReal.ofReal (1 - δ) ≤ conditionedChild m (goodChild v) := by
  obtain ⟨r,hr,h⟩ := original_child_signed_modulus hδ hv
  have hl : Tendsto (fun m : ℕ => 1 / ((m : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [h,hl.eventually_lt_const hr,eventually_gt_atTop 0] with m hm hm' hp
  let := conditionedChild_probability m hp
  have hEq : (goodChild v)ᶜ =ᵐ[conditionedChild m]
      toMeasurable (conditionedChild m) {t | ¬ signedClose v t} := by
    filter_upwards [conditioned_size_ae m] with t ht
    simp [goodChild,ht]
  have hLe : conditionedChild m (goodChild v)ᶜ ≤ ENNReal.ofReal δ := by
    rw [measure_congr hEq,measure_toMeasurable]
    apply le_trans _ hm
    apply measure_mono_ae
    filter_upwards [conditioned_size_ae m] with t ht
    intro hx hy
    apply hx
    intro s
    rw [ht]
    exact signedPath_near hy hm'.le s
  rw [measure_compl (measurableSet_goodChild _) (measure_ne_top _ _),measure_univ] at hLe
  rw [ENNReal.ofReal_sub 1 hδ.le,ENNReal.ofReal_one]
  exact tsub_le_iff_right.mpr ((tsub_le_iff_right.mp hLe).trans_eq (add_comm _ _))

end WP.V5.Brownian.BC.SelectedChildJoint
