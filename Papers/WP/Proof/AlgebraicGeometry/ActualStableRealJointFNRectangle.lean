import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalSlices

/-! Physical FN matrix length and twist coordinates in the real model, including its measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

def split (g n : ℕ) : RealModel (WP.dimension g n) ≃ᵐ FNCoordinateSpace g n :=
  let d := pantsDimension g n
  let e := finSumFinEquiv (m := d) (n := d) |>.trans (finCongr (two_mul d).symm)
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (2*d) => ℝ) e).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => ℝ))

theorem split_preserving (g n : ℕ) : MeasurePreserving (split g n) volume volume := by
  let d := pantsDimension g n
  let e := finSumFinEquiv (m := d) (n := d) |>.trans (finCongr (two_mul d).symm)
  exact (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => ℝ)).comp
    (MeasurePreserving.symm _
      (volume_measurePreserving_piCongrLeft (fun _ : Fin (2*d) => ℝ) e))

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)

def coords (x : BorderedWP.MarkedClass P L) : V := (split g n).symm (F.chart x).val

theorem coords_length (ρ : BorderedWP.MarkedRepresentation P L) (i : Fin (pantsDimension g n)) :
    (split g n (coords F (BorderedWP.toMarkedClass ρ))).1 i =
      physicalLength (ρ.val.hom (D.axis i).deck) := by
  rw [coords, MeasurableEquiv.apply_symm_apply]
  exact F.actualLength _ _

theorem coords_twist (ρ σ : BorderedWP.MarkedRepresentation P L) (i : Fin (pantsDimension g n))
    (t : ℝ) (h : BorderedWP.PhysicalTwistRelation D i ρ σ t) :
    let x := split g n (coords F (BorderedWP.toMarkedClass ρ))
    split g n (coords F (BorderedWP.toMarkedClass σ)) =
      (x.1, fun j => x.2 j + if j = i then t else 0) := by
  simp only [coords, MeasurableEquiv.apply_symm_apply]
  exact F.actualTwist _ _ _ _ h

theorem coords_measurable : MeasurableEmbedding (coords F) :=
  (split g n).symm.measurableEmbedding.comp
    ((MeasurableEmbedding.subtype_coe (fnPositiveCone_open g n).measurableSet).comp
      F.chart.toMeasurableEquiv.measurableEmbedding)

theorem coords_map (S : Set (BorderedWP.MarkedClass P L)) :
    ((BorderedWP.markedFNMeasure F).restrict S).map (coords F) =
      volume.restrict (coords F '' S) := by
  let f : BorderedWP.MarkedClass P L → FNCoordinateSpace g n := Subtype.val ∘ F.chart
  have hf : MeasurableEmbedding f :=
    (MeasurableEmbedding.subtype_coe (fnPositiveCone_open g n).measurableSet).comp
      F.chart.toMeasurableEquiv.measurableEmbedding
  have hMap : (BorderedWP.markedFNMeasure F).map f =
      (volume : Measure (FNCoordinateSpace g n)).restrict (fnPositiveCone g n) := by
    rw [BorderedWP.markedFNMeasure,
      Measure.map_map hf.measurable F.chart.symm.continuous.measurable]
    have hc : f ∘ F.chart.symm = Subtype.val := by funext x; simp [f]
    rw [hc, positiveCoordinateMeasure_map]
  have h₁ := hf.restrict_map (BorderedWP.markedFNMeasure F) (f '' S)
  rw [preimage_image_eq _ hf.injective, hMap,
    Measure.restrict_restrict_of_subset (show f '' S ⊆ fnPositiveCone g n from
      image_subset_iff.mpr fun x _ => (F.chart x).property)] at h₁
  have he := (split g n).symm.measurableEmbedding
  have h₂ := he.restrict_map volume ((split g n).symm '' (f '' S))
  rw [preimage_image_eq _ he.injective, (MeasurePreserving.symm _ (split_preserving g n)).map_eq,
    h₁, Measure.map_map he.measurable hf.measurable, image_image] at h₂
  exact h₂.symm

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
