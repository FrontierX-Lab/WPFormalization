import Papers.WP.Proof.External.Classical.ActualInverseChartRestriction

/-! Contraction along one section trivializes the extra tensor factor on its chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

open WP.Geometry.ModuleHomSheaf.LineFrame

variable {L : W.Modules}

open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {T : Scheme.{0}} (t : T ⟶ W) {U : W.Opens}

variable (s : L ⟶ unit W) (e : L.over U ≅ (unit W).over U)

/-- Regard a section as a global element of the dual. -/
def sectionIntoDual : unit W ⟶ lineDual L :=
  (homUnitIso W (unit W)).inv ≫ mapHom W (unit W) (unit W) s (𝟙 (unit W))

/-- On the chart the section is precisely the inverse of the induced dual frame. -/
theorem sectionIntoDual_frame (hs : s.over U = e.hom) :
    (sectionIntoDual s).over U = (overHomFrameIso W L (unit W) e).inv := by
  ext A
  let V := A.unop.left
  let z := (1 : Γ(W, V))
  let h : V ≤ U := A.unop.hom.le
  change s.over V ≫ (unitSectionEquiv W (unit W) V).symm z ≫ 𝟙 _ =
    (restrictedFrame W L e h).hom ≫ (unitSectionEquiv W (unit W) V).symm z
  rw [Category.comp_id, ← restrict_over W s h, hs]
  rfl

variable (M : W.Modules)

/-- Apply the Hom in the tensor step to the chosen section of the dual. -/
def sectionContraction : (lineStep L).obj M ⟶ M :=
  mapHom W (lineDual L) M (sectionIntoDual s) (𝟙 M) ≫ (homUnitIso W M).hom

/-- This map identifies the tensor step with the previous module throughout the chart. -/
theorem sectionContraction_frame (hs : s.over U = e.hom) :
    (sectionContraction s M).over U =
      (overHomFrameIso W (lineDual L) M (overHomFrameIso W L (unit W) e)).hom := by
  ext A z
  let V := A.unop.left
  let h : V ≤ U := A.unop.hom.le
  change unitSectionEquiv W M V ((sectionIntoDual s).over V ≫ z ≫ 𝟙 _) =
    unitSectionEquiv W M V (restrict W _ _ h (overHomFrameIso W L (unit W) e).inv ≫ z)
  rw [Category.comp_id, ← restrict_over W (sectionIntoDual s) h, sectionIntoDual_frame s e hs]

end WP.NefFoundations
