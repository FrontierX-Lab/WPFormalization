import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedChartRestriction

/-! Remove the Cartesian identity change of charts from a conormal comparison. -/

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

variable {S T V : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n) (i : Fin n)
local notation "G" => cartesianStableFamily F (𝟙 S)

theorem identity_apply (e : unit S ≅ markedCotangent F i)
    (τ : T ⟶ V) (f : V ⟶ (G).prestable.curve) (b : T ⟶ S)
    (h : τ ≫ f = b ≫ (G).prestable.marks i)
    (w : V ⟶ F.prestable.curve) (hw : f ≫ pullback.fst F.prestable.projection (𝟙 S) = w)
    (h' : τ ≫ w = b ≫ F.prestable.marks i) :
    (framePullback b (inducedFrame F (𝟙 S) i e)).hom ≫
        conormalMap ((G).prestable.marks i) τ f b h =
    (framePullback b e).hom ≫ conormalMap (F.prestable.marks i) τ w b h' :=
  paste_frame_eq (F.prestable.marks i) ((G).prestable.marks i) τ
    (pullback.fst F.prestable.projection (𝟙 S)) (𝟙 S)
    (cartesianMarks_fst _ _ _ F.prestable.section_eq i) f b h e hw (Category.comp_id b) h'


end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
