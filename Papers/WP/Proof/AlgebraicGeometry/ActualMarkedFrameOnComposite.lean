import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedTransitionPullback

/-! Pullback of a marked frame from a single base via an intermediate chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {B C S T : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily B g n)
    (f : C ⟶ B) (p : T ⟶ C) (k : Fin n)

local notation "F₁" => cartesianStableFamily F f
local notation "F₂" => cartesianStableFamily F (p ≫ f)
local notation "P" => Scheme.Modules.pullback
local notation "J" => Scheme.Modules.pullbackComp

def baseChangeIso (F : StableMarkedCurveFamily B g n) (f : C ⟶ B) (k : Fin n) :
    (P f).obj (markedCotangent F k) ≅ markedCotangent (cartesianStableFamily F f) k :=
  @asIso _ _ _ _ (stableMarkedCotangent_baseChangeMap F f k)
    (stableMarkedCotangent_baseChangeMap_isIso F f k)

theorem composition_left :
    (((cartesianStableFamilyComposition f p).app F).hom).iso.inv ≫
      pullback.fst (F₁).prestable.projection p ≫ pullback.fst F.prestable.projection f =
      pullback.fst F.prestable.projection (p ≫ f) := by
  change (iteratedPullbackIso F.prestable.projection f p).inv ≫
    pullback.fst (pullback.snd F.prestable.projection f) p ≫
    pullback.fst F.prestable.projection f = _
  rw [← iteratedPullbackIso_fst, Iso.inv_hom_id_assoc]

theorem induced_composition (r : unit C ≅ (P f).obj (markedCotangent F k)) :
    inducedFrame (F₁) p k (r ≪≫ baseChangeIso F f k) ≪≫
      stableMarkedCotangent_iso (((cartesianStableFamilyComposition f p).app F).hom) k =
      framePullback p r ≪≫ (J p f).app (markedCotangent F k) ≪≫ baseChangeIso F (p ≫ f) k := by
  apply Iso.ext
  rw [induced_action,framePullback_post]
  simp only [baseChangeIso,Iso.trans_hom,Functor.mapIso_hom,asIso_hom,Iso.app_hom,
    Category.assoc (obj := T.Modules)]
  unfold stableMarkedCotangent_baseChangeMap
  rw [conormal_comp]
  congr 1
  congr 1
  congr 1
  exact (Category.assoc _ _ _).trans (composition_left F f p)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
