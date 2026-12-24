import Papers.WP.Proof.External.Classical.ActualPositiveSectionSystem

/-! Propagate the ascending chain condition from an actual hyperplane
to the ambient section system. -/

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


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


theorem System.Comparison.reflect_chain {V D : System K ι}
    (r : System.Comparison V D) (hr : ∀ n, Function.Injective (r.map n))
    (h : D.ChainCondition) : V.ChainCondition := by
  intro A ha hs
  obtain ⟨N, hn⟩ := h (r.image ∘ A) (r.image_mono.comp ha) (fun j => r.invariant_image (hs j))
  refine ⟨N, fun j hj => le_antisymm (ha hj) ?_⟩
  intro n v hv
  have hx : r.map n v ∈ r.image (A j) n := ⟨v, hv, rfl⟩
  have he : r.image (A N) = r.image (A j) := hn j hj
  rw [← he] at hx
  obtain ⟨w, hw, hwe⟩ := hx
  exact hr n hwe ▸ hw

variable (hp : HasUnitFrames P) (p : ι → (lineDual P ⟶ unit W))

theorem section_chain_iso (e : F ≅ G)
    (h : (sectionSystem q hp p G).ChainCondition) : (sectionSystem q hp p F).ChainCondition :=
  (sectionComparison q hp p e.hom).reflect_chain
    (fun n => (globalIso q ((powerStep P n).mapIso e)).injective) h

theorem section_chain_step (g : F ⟶ G) (i : ι)
    (w : mulSection (p i) F ≫ (lineStep P).map g = 0)
    (hs : (ShortComplex.mk (mulSection (p i) F) ((lineStep P).map g) w).ShortExact)
    (hf : Module.Finite K (globalSpace q F)) (h : (sectionSystem q hp p G).ChainCondition) :
    (sectionSystem q hp p F).ChainCondition := by
  let _ : Module.Finite K ((sectionSystem q hp p F).obj 0) := hf
  obtain ⟨O, ho, _, ⟨e⟩⟩ := hp.affine_cover
  let S := ShortComplex.mk (mulSection (p i) F) ((lineStep P).map g) w
  apply (sectionComparison q hp p g).lift_chain h i
  intro n
  exact nativeMap_exact q _ (powerStep_shortExact P O ho e n S hs) 0

theorem section_chain_finite (C : SurfacePointCut q) (i : ι)
    (e : (lineDual P).over U ≅ (unit W).over U) (he : (p i).over U = e.hom)
    (hC : Set.range C.i ⊆ (U : Set W)) :
    (sectionSystem q hp p (pointSheaf C)).ChainCondition := by
  obtain ⟨O, ho, _, ⟨u⟩⟩ := hp.affine_cover
  let _ := C.functions_finite_rank.1
  let _ : Module.Finite K ((sectionSystem q hp p (pointSheaf C)).obj 0) :=
    Module.Finite.equiv (nativePointFunctions C).symm
  let _ := finite_frame_isIso e C (p i) he hC (powerStep_point P O ho u C 1).some
  apply System.chain_of_onto i
  intro n
  exact (globalIso q ((powerStep P n).mapIso (asIso (mulSection (p i) (pointSheaf C))))).surjective

end GradedSections
end WP.NefFoundations
