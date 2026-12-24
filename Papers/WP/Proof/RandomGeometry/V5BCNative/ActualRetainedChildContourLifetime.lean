import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedChildJoint.Conditional
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourHeight

/-! The observed contour lifetime of the actual retained large child,
at its physical nonroot leaf count, has the original conditional law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal unitInterval

namespace WP.V5.Brownian.BC.SelectedChildJoint

open Common ChildLaw StarFactor VertexRoot

local instance : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)

/-- The selected child remains marked by its actual complete decoration,
and a forest with no selected large child remains at the cemetery. -/
def recordedChildContourLifetime (n : ℕ) : Measure (Unit ⊕ (CompleteDecoration × C(I, ℝ))) :=
  (recordedJointLaw n).map (Sum.map id (fun p => (p.1, finiteNormalizedContourHeight p.2)))

set_option maxHeartbeats 800000 in
-- The proof uses the actual joint conditional kernel on typed Borel products.
/-- On Borel live windows, the same recorded child contour lifetime is
conditioned at the residual nonroot count. The cemetery is excluded by the window. -/
theorem actual_recorded_child_contour_lifetime (n : ℕ)
    (A : Set (CompleteDecoration × C(I, ℝ))) (hA : MeasurableSet A)
    (hLive : ∀ p ∈ A, n / 2 < n - completeSideMass p.1) :
    recordedChildContourLifetime n (Sum.inr '' A) =
      ∫⁻ d, ((fixedSizeTreeMeasure (Real.pi / 2) (n - completeSideMass d)).map
        finiteNormalizedContourHeight) (Prod.mk d ⁻¹' A)
        ∂((rootNormalizer n)⁻¹ • allPortsLiveLaw n) := by
  let f (p : CompleteDecoration × FiniteTree) := (p.1, finiteNormalizedContourHeight p.2)
  have hf : Measurable f := measurable_fst.prodMk
    (measurable_finiteNormalizedContourHeight.comp measurable_snd)
  have hInr : MeasurableSet (Sum.inr '' A : Set (Unit ⊕ (CompleteDecoration × C(I, ℝ)))) :=
    hA.inr_image
  change (recordedJointLaw n).map (Sum.map id f) (Sum.inr '' A) = _
  rw [Measure.map_apply (measurable_id.sumMap hf) hInr]
  have hPre : Sum.map (id : Unit → Unit) f ⁻¹' (Sum.inr '' A) =
      Sum.inr '' (f ⁻¹' A) := by
    ext u
    cases u with
    | inl u =>
      constructor
      · rintro ⟨q,hq,he⟩
        cases he
      · rintro ⟨q,hq,he⟩
        cases he
    | inr u =>
      constructor
      · rintro ⟨q,hq,he⟩
        refine ⟨u,?_,rfl⟩
        change f u ∈ A
        exact (Sum.inr.inj he) ▸ hq
      · rintro ⟨q,hq,he⟩
        have he' := Sum.inr.inj he
        subst q
        exact ⟨f u,hq,rfl⟩
  rw [hPre,actual_recordedJointLaw_conditional_child n _ (hf hA),
    Measure.bind_apply (hf hA) (retainedChildKernel n).measurable.aemeasurable]
  apply lintegral_congr
  intro d
  have hMk : Measurable (Prod.mk d : C(I, ℝ) → CompleteDecoration × C(I, ℝ)) :=
    measurable_const.prodMk measurable_id
  have hA' := hA.preimage hMk
  rw [retainedChildKernel_apply n d _ (hf hA),
    Measure.map_apply measurable_finiteNormalizedContourHeight hA']
  change conditionedChild (n - completeSideMass d)
    (finiteNormalizedContourHeight ⁻¹' (Prod.mk d ⁻¹' A)) = _
  by_cases h : n / 2 < n - completeSideMass d
  · rw [conditionedChild_eq_fixedSize _ (by omega)]
  · have hEmpty : Prod.mk d ⁻¹' A = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr (fun u hu => h ?_)
      exact hLive (d,u) hu
    rw [hEmpty,preimage_empty,measure_empty,measure_empty]

end WP.V5.Brownian.BC.SelectedChildJoint
