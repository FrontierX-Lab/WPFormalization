import Papers.WP.Proof.Geometry.PointedProbabilityDefinitions
import Papers.WP.Proof.Geometry.CompleteFinitePointedGPClass

/-! The original representative infimum is the pointed GP cost on any representative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Metric Set Function
open scoped Topology ENNReal NNReal

namespace WP.V5.MeasuredGeometry.Sampling


def bundle (X : PolishPointedProbability) : CompleteFinitePointed :=
  ⟨X.toPointedMeasured,X.complete,inferInstanceAs (IsFiniteMeasure X.measure)⟩

def supp (X : PolishPointedProbability) : PointedMeasured where
  Carrier := rootedSupport X.toPointedMeasured
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := ⟨X.root, Or.inr rfl⟩
  measure := X.measure.comap (Subtype.val : rootedSupport X.toPointedMeasured → X)

theorem supp_closed (X : PolishPointedProbability) :
    IsClosed (rootedSupport X.toPointedMeasured) :=
  X.measure.isClosed_support.union isClosed_singleton

theorem supp_map (X : PolishPointedProbability) :
    (supp X).measure.map (Subtype.val : rootedSupport X.toPointedMeasured → X) = X.measure := by
  change (X.measure.comap (Subtype.val : rootedSupport X.toPointedMeasured → X)).map
    Subtype.val = _
  rw [map_comap_subtype_coe (supp_closed X).measurableSet]
  apply Measure.restrict_eq_self_of_ae_mem
  have h : ∀ᵐ x ∂X.measure, x ∈ X.measure.support := X.measure.support_mem_ae
  exact h.mono fun _ hx => Or.inl hx

theorem supp_zero (X Y : PolishPointedProbability)
    (f : supp X → Y) (hf : Isometry f) (hr : f (supp X).root = Y.root)
    (hm : (supp X).measure.map f = Y.measure) :
    compactGP Y.toPointedMeasured (supp X) = 0 := by
  let _ : CompleteSpace Y.toPointedMeasured := Y.complete
  let _ : IsFiniteMeasure Y.toPointedMeasured.measure :=
    inferInstanceAs (IsFiniteMeasure Y.measure)
  let _ : CompleteSpace (supp X) := (supp_closed X).completeSpace_coe
  have hu : (supp X).measure univ = Y.measure univ := by
    rw [← hm, Measure.map_apply hf.continuous.measurable MeasurableSet.univ]
    rfl
  let _ : IsFiniteMeasure (supp X).measure := ⟨by rw [hu]; exact measure_lt_top _ _⟩
  refine le_antisymm ((complete_finite_gp_le_of_dominated_inclusion
    Y.toPointedMeasured (supp X) f hf hr hm.le).trans ?_) (compact_gp_nonneg _ _)
  rw [hu,tsub_self,ENNReal.toReal_zero]

theorem support_zero (X Y : PolishPointedProbability)
    (h : RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured) :
    compactGP X.toPointedMeasured Y.toPointedMeasured = 0 := by
  obtain ⟨e,he,hm⟩ := h
  let f := (Subtype.val : rootedSupport X.toPointedMeasured → X)
  let g := (Subtype.val : rootedSupport Y.toPointedMeasured → Y)
  have hx := supp_zero X X f isometry_subtype_coe rfl (supp_map X)
  have hy := supp_zero X Y (g ∘ e) (isometry_subtype_coe.comp e.isometry)
    (congrArg g he) (by
      rw [← Measure.map_map measurable_subtype_coe e.isometry.continuous.measurable]
      exact (congrArg (Measure.map g) hm).trans (supp_map Y))
  let _ : CompleteSpace (supp X) := (supp_closed X).completeSpace_coe
  let _ : IsFiniteMeasure (supp X).measure := by
    have hu := congrArg (fun μ : Measure X => μ univ) (supp_map X)
    simp only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ] at hu
    exact ⟨hu.trans_lt (measure_lt_top _ _)⟩
  let Z : CompleteFinitePointed := ⟨supp X,inferInstance,inferInstance⟩
  have h₁ : toCompleteFiniteGP (bundle X) = toCompleteFiniteGP Z := dist_eq_zero.mp hx
  have h₂ : toCompleteFiniteGP (bundle Y) = toCompleteFiniteGP Z := dist_eq_zero.mp hy
  exact dist_eq_zero.mpr (h₁.trans h₂.symm)

def intoGP : PointedProbabilityClass → CompleteFiniteGP :=
  Quot.lift (fun X => toCompleteFiniteGP (bundle X))
    (fun X Y h => dist_eq_zero.mp (support_zero X Y h))

theorem class_dist (x y : PointedProbabilityClass) :
    pointedProbabilityGPDistance x y = dist (intoGP x) (intoGP y) := by
  unfold pointedProbabilityGPDistance
  suffices {δ : ℝ | ∃ X Y : PolishPointedProbability,
      toPointedProbabilityClass X = x ∧ toPointedProbabilityClass Y = y ∧
      δ = compactGP X.toPointedMeasured Y.toPointedMeasured} =
      {dist (intoGP x) (intoGP y)} by rw [this,csInf_singleton]
  ext δ
  constructor
  · rintro ⟨X,Y,rfl,rfl,rfl⟩
    rfl
  rintro (rfl : δ = _)
  obtain ⟨X,rfl⟩ := Quot.exists_rep x
  obtain ⟨Y,rfl⟩ := Quot.exists_rep y
  exact ⟨X,Y,rfl,rfl,rfl⟩

theorem representative_dist (X Y : PolishPointedProbability) :
    pointedProbabilityGPDistance (toPointedProbabilityClass X) (toPointedProbabilityClass Y) =
      compactGP X.toPointedMeasured Y.toPointedMeasured :=
  class_dist _ _

end WP.V5.MeasuredGeometry.Sampling
