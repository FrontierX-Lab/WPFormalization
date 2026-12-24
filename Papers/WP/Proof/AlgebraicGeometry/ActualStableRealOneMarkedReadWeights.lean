import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkedModelAction
import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkedAffineReadout

/-! On every actual comparison the transition of the marked cotangent gives the
weight-four and weight-six changes of short Weierstrass coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open WeierstrassProjective
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
open WP.Geometry.GlobalConormal WP.Geometry.SectionConormal.Comparison
open scoped TensorProduct
local notation:max "aff " R:max => Spec (CommRingCat.of R)

open ComplexEtale

variable {i j : Index normalized} {x y : Model 1}
local notation "T" => Spec (CommRingCat.of ℂ)

set_option maxHeartbeats 44000 in
-- Identify the actual transition on normalized charts.
theorem scalar_identification
    (a : (fullPieces frame).curve i x ⟶ (fullPieces frame).curve j y) :
    Pieces.scalarOf a 0 =
      complexPointEval (𝟙 (T)) (markedCotangentTransition
        (F := idFamily i.1) (G := idFamily j.1) (p := atPoint x) (q := atPoint y)
        a 0 (frame i.1 0) (frame j.1 0)).val := rfl

set_option maxHeartbeats 495000 in
-- Evaluate the same geometric transition via both pullback paths on the infinity chart.
theorem scalar_equations (a : (fullPieces frame).curve i x ⟶ (fullPieces frame).curve j y) :
    let u := Pieces.scalarOf a 0
    u ^ 4 * (if i.1 then 1 else x 0) = (if j.1 then 1 else y 0) ∧
      u ^ 6 * (if i.1 then x 0 else 1) = (if j.1 then y 0 else 1) := by
  obtain ⟨e, he, hm, ht⟩ := fibre_coord j y
  obtain ⟨u, hA, hB, hu⟩ := model_compare a e he hm
  let F := idFamily i.1
  let G := idFamily j.1
  let C := aValue j.1 y
  let D := bValue j.1 y
  let H := cartesianStableFamily G (atPoint y)
  let m := H.prestable.marks 0
  let l : projectiveCurve ℂ C D ⟶ H.prestable.curve := e.hom
  let z := infinityOpen ℂ C D ≫ l
  have hz : infinityMark ℂ C D ≫ z = 𝟙 (T) ≫ m := by
    unfold z
    rw [← Category.assoc, show infinityMark ℂ C D ≫ infinityOpen ℂ C D = _
      from infinity_factor ℂ C D, Category.id_comp]
    exact hm 0
  let η := infinityAugmentation ℂ C D
  let p : unit (T) ≅ conormal (sectionMap η) := (parameterIso ℂ C D).symm
  have hs : Pieces.scalarOf a 0 = u.val := by
    let f : H.prestable.curve ⟶ F.prestable.curve :=
      a.iso.inv ≫ pullback.fst F.prestable.projection (atPoint x)
    have hf : m ≫ f = atPoint x ≫ F.prestable.marks 0 := by
      unfold f
      rw [← Category.assoc, show m ≫ a.iso.inv = _ from a.symm.marks 0]
      exact cartesianMarks_fst _ _ _ F.prestable.section_eq 0
    let g : H.prestable.curve ⟶ G.prestable.curve := pullback.fst G.prestable.projection (atPoint y)
    have hg : m ≫ g =
        atPoint y ≫ G.prestable.marks 0 := cartesianMarks_fst _ _ _ G.prestable.section_eq 0
    have hr : Reads (A := coeffA i.1) (B := coeffB i.1) (C := C) (D := D)
        (e.hom ≫ f ≫ pullback.fst (normalized i.1).family.prestable.projection (𝟙 X₁)) u.val := by
      unfold f
      rw [Category.assoc]
      exact hu
    have h : Reads (A := coeffA j.1) (B := coeffB j.1) (C := C) (D := D)
        (e.hom ≫ toOriginal j y) 1 := by
      rw [ht]
      exact model_reads_base j y
    have h₁ := path_evaluates i.1 0 m f (atPoint x) hf l hz hr
    have h₂ := path_evaluates j.1 0 m g (atPoint y) hg l hz h
    rw [scalar_identification]
    exact read_point_evaluates (F := F) (G := G) (s := atPoint x) (t := atPoint y)
      a 0 (frame i.1 0) (frame j.1 0) (sectionMap η) z p u m f g rfl rfl rfl
      hz hf hg h₁ h₂
  dsimp only
  rw [hs]
  rw [a_eq, a_eq] at hA
  rw [b_eq, b_eq] at hB
  exact ⟨hA, hB⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
