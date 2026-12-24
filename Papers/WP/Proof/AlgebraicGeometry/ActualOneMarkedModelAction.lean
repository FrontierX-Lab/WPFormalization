import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkedFibreCoordinates

/-! The two paths from an arbitrary arrow to the original normalized families
read the unit of the corresponding short cubic isomorphism. -/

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

theorem model_reads_base (i : Index normalized) (x : Model 1) :
    Reads (A := coeffA i.1) (B := coeffB i.1) (C := aValue i.1 x) (D := bValue i.1 x)
      (coefficientModel i x) 1 := by
  let _ := (eval x).toAlgebra
  exact reads_base (coeffA i.1) (coeffB i.1)

theorem model_compare (a : atCurve i x ⟶ atCurve j y)
    (e : model j y ≅ (atCurve j y).prestable.curve)
    (he : e.hom ≫ (atCurve j y).prestable.projection = modelBase j y)
    (hm : ∀ k, modelMark j y ≫ e.hom = (atCurve j y).prestable.marks k) :
    ∃ u : ℂˣ, (u : ℂ) ^ 4 * aValue i.1 x = aValue j.1 y ∧
      (u : ℂ) ^ 6 * bValue i.1 x = bValue j.1 y ∧
      Reads (A := coeffA i.1) (B := coeffB i.1) (C := aValue j.1 y) (D := bValue j.1 y)
        (e.hom ≫ a.iso.inv ≫ toOriginal i x) (u : ℂ) := by
  obtain ⟨E, hE, hM, hT⟩ := fibre_coord i x
  let d : MarkedCubicIso ℂ (aValue j.1 y) (bValue j.1 y) (aValue i.1 x) (bValue i.1 x) :=
    { iso := e ≪≫ a.iso.symm ≪≫ E.symm
      hom_over := by
        change (e.hom ≫ a.iso.inv ≫ E.inv) ≫ modelBase i x = modelBase j y
        rw [← hE, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
          show a.iso.inv ≫ _ = _ from a.symm.hom_over, he]
      marks := by
        intro k
        change modelMark j y ≫ e.hom ≫ a.iso.inv ≫ E.inv = modelMark i x
        rw [← Category.assoc, hm k, ← Category.assoc,
          show _ ≫ a.iso.inv = _ from a.symm.marks k, ← hM k,
          Category.assoc, E.hom_inv_id, Category.comp_id] }
  let _ := (eval x).toAlgebra
  obtain ⟨u, hA, hB, hr⟩ := Reads.of_iso (A := coeffA i.1) (B := coeffB i.1)
    (isUnit_iff_ne_zero.mpr (by norm_num)) (isUnit_iff_ne_zero.mpr (by norm_num)) d
  refine ⟨u, hA, hB, ?_⟩
  have hp : d.iso.hom ≫ coefficientModel i x = e.hom ≫ a.iso.inv ≫ toOriginal i x := by
    change (e.hom ≫ a.iso.inv ≫ E.inv) ≫ coefficientModel i x = _
    rw [← hT, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← hp]
  exact hr

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
