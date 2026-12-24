import Papers.WP.Proof.AlgebraicGeometry.ActualSchematicImageProperOfChartSections

/-! Properness of the actual schematic image via a finite set of coordinates on
each ambient chart. Finiteness is tested on the original inverse images only. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y S : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f]

/-- Finite modules of sections on the preimages of the affine ratio charts suffice.
Only the source must be covered, and no finite type assumption on the ambient
scheme or on its section algebra is needed. -/
theorem actualSchematicImage_proper_of_ratioCharts [IsAffine S] (q : Y ⟶ S)
    [IsSeparated q] [Surjective f.toImage] [IsProper (f ≫ q)]
    {ι : Type} (U : ι → Y.affineOpens) (hU : ∀ x : X, ∃ i, f x ∈ (U i).val)
    (A : ι → CommRingCat.{0}) [∀ i, IsNoetherianRing (A i)]
    (a : ∀ i, Γ(S, ⊤) ⟶ A i) (b : ∀ i, A i ⟶ Γ(Y, (U i).val))
    (ha : ∀ i, (a i).hom.FiniteType)
    (hbase : ∀ i, a i ≫ b i = q.appLE ⊤ (U i).val le_top)
    (hfinite : ∀ i, (b i ≫ f.app (U i).val).hom.Finite) :
    IsProper (f.imageι ≫ q) := by
  let _ : IsProper (f.toImage ≫ f.imageι ≫ q) := by
    rw [← Category.assoc, f.toImage_imageι]
    infer_instance
  refine actualSchematicImage_proper_of_chartSections f (f.imageι ≫ q) U ?_
    A a (fun i => b i ≫ f.imageι.app (U i).val) ha ?_ ?_
  · apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := f.toImage.surjective y
    obtain ⟨i, hi⟩ := hU x
    refine Opens.mem_iSup.mpr ⟨i, ?_⟩
    change (f.toImage ≫ f.imageι) x ∈ (U i).val
    rw [f.toImage_imageι]
    exact hi
  · intro i
    rw [← Category.assoc, hbase i, f.imageι.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  · intro i
    have aux (g : X ⟶ Y) (hg : g = f) : (b i ≫ g.app (U i).val).hom.Finite := by
      subst g
      exact hfinite i
    rw [Category.assoc, ← Scheme.Hom.comp_app]
    exact aux _ f.toImage_imageι

end WP.AlgebraicGeometry.MarkedCurves
