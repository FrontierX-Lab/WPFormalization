import Papers.WP.Proof.RandomGeometry.V5BCNative.AreaPointAugmentation.RefreshAlgebra

/-! OWN exact invariance of the original finite marked-code law under an
independent refresh of its ideal-triangle area point. No size restriction
or replacement probability model is introduced. -/
noncomputable section
namespace WP.V5.Brownian.BC.AreaPointAugmentation
open Common VertexRoot FiniteUniformRootMark MeasureTheory Set
open WP.V5.Brownian.BC.Geometry

/-- The SAME triangle area law, with every other recorded datum fixed. -/
def sourcePointKernel (q : MarkedCode) : Measure MarkedCode :=
  triangleProbability.map (replaceMarkedPoint q)

theorem measurable_sourcePointKernel : Measurable sourcePointKernel := by
  let := triangleProbability_probability
  exact measurable_map_sections _ _ measurable_replaceMarkedPoint

lemma refresh_bind {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (f : A → Measure B) (κ : B → Measure B)
    (hf : Measurable f) (hκ : Measurable κ)
    (hi : ∀ a, (f a).bind κ=f a) : (μ.bind f).bind κ=μ.bind f := by
  rw [Measure.bind_bind hf.aemeasurable hκ.aemeasurable]
  exact Measure.bind_congr_right (Filter.Eventually.of_forall hi)

private def insertSource (t : FiniteTree) (i : Index t.1)
    (p : Fin (indexDegree i) × Triangle) : MarkedCode :=
  ⟨t.1,(t.2,⟨i,p⟩)⟩

private theorem measurable_insertSource (t : FiniteTree) (i : Index t.1) :
    Measurable (insertSource t i) :=
  (WP.V5.BC.measurable_sigma_inclusion t.1).comp
    (measurable_const.prodMk (WP.V5.BC.measurable_sigma_inclusion i))

private theorem source_corner_refresh (t : FiniteTree) (i : Index t.1) :
    (((uniformIndexCorner i).prod triangleProbability).map (insertSource t i)).bind
      sourcePointKernel =
        ((uniformIndexCorner i).prod triangleProbability).map (insertSource t i) := by
  let := triangleProbability_probability
  apply actual_mapped_product_point_refresh _ _ _ (measurable_insertSource t i)
    sourcePointKernel measurable_sourcePointKernel
  intro c z
  rw [Measure.map_map (f := Prod.mk c) (measurable_insertSource t i)
    (measurable_const.prodMk measurable_id)]
  rfl

private theorem attachMark_expansion (t : FiniteTree) :
    attachMark t=(uniformIndex t.1).bind (fun i =>
      ((uniformIndexCorner i).prod triangleProbability).map (insertSource t i)) := by
  have hm : Measurable (fun m : Mark t.1 => (⟨t.1,(t.2,m)⟩ : MarkedCode)) :=
    (WP.V5.BC.measurable_sigma_inclusion t.1).comp
      (measurable_const.prodMk measurable_id)
  rw [attachMark,markMeasure,map_after_bind _ _ _ (measurable_of_countable _) hm]
  apply Measure.bind_congr_right
  apply Filter.Eventually.of_forall
  intro i
  change (((uniformIndexCorner i).prod triangleProbability).map (Sigma.mk i)).map
    (fun m : Mark t.1 => (⟨t.1,(t.2,m)⟩ : MarkedCode)) = _
  rw [Measure.map_map hm (WP.V5.BC.measurable_sigma_inclusion i)]
  rfl

theorem actual_attachMark_point_refresh (t : FiniteTree) :
    (attachMark t).bind sourcePointKernel=attachMark t := by
  rw [attachMark_expansion]
  exact refresh_bind _ _ _ (measurable_of_countable _) measurable_sourcePointKernel
    (source_corner_refresh t)

/-- All theta and all raw sizes: the identity is measure-level and never
fills the zero-size law with an arbitrary probability. -/
theorem actual_markedCodeLaw_point_refresh (θ : ℝ) (N : ℕ) :
    (markedCodeLaw θ N).bind sourcePointKernel=markedCodeLaw θ N :=
  refresh_bind _ _ _ measurable_attachMark measurable_sourcePointKernel
    actual_attachMark_point_refresh

end WP.V5.Brownian.BC.AreaPointAugmentation
