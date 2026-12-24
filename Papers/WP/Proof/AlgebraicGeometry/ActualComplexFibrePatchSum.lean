import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreJacobian

/-! The countable collection of inverse branches is a product measure on a single
measurable space, with no finiteness or uniformity required of the fibre cardinality. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch

variable {d e : ℕ}

abbrev Parameter := ℕ × RealModel 1

def parameterMeasure : Measure Parameter :=
  Measure.sum (fun k : ℕ => (volume : Measure (RealModel 1)).map (Prod.mk k))

instance : SFinite parameterMeasure := by
  unfold parameterMeasure
  infer_instance

abbrev Column (d : ℕ) := RealModel d × Parameter

def addIndex (k : ℕ) (z : RealModel d × RealModel 1) : Column d := (z.1, k, z.2)

theorem indexed_measure (d : ℕ) :
    (volume : Measure (RealModel d)).prod parameterMeasure =
      Measure.sum (fun k => (volume : Measure (RealModel d × RealModel 1)).map (addIndex k)) := by
  rw [parameterMeasure, Measure.prod_sum_right]
  apply congrArg Measure.sum
  funext k
  let v := (volume : Measure (RealModel 1))
  have h : MeasurePreserving (Prod.mk k) v (v.map (Prod.mk k)) := ⟨by fun_prop, rfl⟩
  exact ((MeasurePreserving.id (volume : Measure (RealModel d))).prod h).map_eq.symm

def applyPatch {A : Type} (h : e = d + 1) (f : ℕ → RealModel e → A) (z : Column d) : A :=
  f z.2.1 (coordinates h (z.1,z.2.2))

theorem applyPatch_measurable {A : Type} [MeasurableSpace A] (h : e = d + 1)
    {f : ℕ → RealModel e → A} (hf : ∀ k, Measurable (f k)) :
    Measurable (applyPatch h f) := by
  let g : ℕ × RealModel e → A := fun p => f p.1 p.2
  have hg : Measurable g := measurable_from_prod_countable_right hf
  have hm := (coordinates_preserving h).measurable
  exact hg.comp (show Measurable (fun z : Column d =>
    (z.2.1, coordinates h (z.1,z.2.2))) by fun_prop)

theorem map_one (f : Column d → RealModel e) (hf : Measurable f)
    (r : Column d → ℝ≥0∞) (hr : Measurable r) (k : ℕ) :
    (((volume : Measure (RealModel d × RealModel 1)).map (addIndex k)).withDensity r).map f =
      ((volume : Measure (RealModel d × RealModel 1)).withDensity (r ∘ addIndex k)).map
        (f ∘ addIndex k) := by
  have hm : Measurable (addIndex (d := d) k) := by unfold addIndex; fun_prop
  rw [← map_density hm rfl hr, Measure.map_map hf hm]

theorem column_volume (h : e = d + 1) (P : ℕ → Patch e) :
    (((volume : Measure (RealModel d)).prod parameterMeasure).withDensity
      (fun z => ↑(applyPatch h (fun k => (P k).weight) z))).map
        (applyPatch h (fun k => (P k).fn)) =
    Measure.sum (fun k => volume.withDensity fun z => ↑((P k).share z)) := by
  have hf := applyPatch_measurable h fun k => (P k).measurable_fn
  have hr := (applyPatch_measurable h fun k => (P k).weight_measurable).coe_nnreal_ennreal
  rw [indexed_measure, withDensity_sum, Measure.map_sum hf.aemeasurable]
  apply congrArg Measure.sum
  funext k
  rw [map_one _ hf _ hr k]
  have he := coordinates_preserving h
  rw [← (P k).weight_volume]
  change Measure.map ((P k).fn ∘ coordinates h)
    (volume.withDensity ((fun z => (↑((P k).weight z) : ℝ≥0∞)) ∘ coordinates h)) = _
  rw [← Measure.map_map (P k).measurable_fn he.measurable,
    map_density he.measurable he.map_eq (P k).weight_measurable.coe_nnreal_ennreal]

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
