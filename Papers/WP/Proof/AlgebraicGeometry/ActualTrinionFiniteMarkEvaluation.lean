import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedLineAffineEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorSectionVanishing

/-! The two marked evaluations of the original third marked Cartier
line are compatible with actual affine base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.RelativeP1
open WP.Geometry.ModuleHomSheaf.Pullback WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "pull" => actualMarkedLinePullSection

variable {R : Type} [CommRing R] (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3)
private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev σ := F.prestable.marks
private abbrev M := actualSingleMarkDivisorLine F 2
private abbrev t₀ := actualSingleMarkDivisorSection F 2
private abbrev GlobalSections := ((affineGroundModuleSheafFunctor (q F)).obj (M F)).obj.obj (op ⊤)

/-- The original third divisor section frames either of the finite marks. -/
theorem actualTrinionFiniteMarkFrame (i : Fin 3) (hi : i ≠ 2) : IsIso (pull (σ F i) (t₀ F)) := by
  let : IsIso ((Scheme.Modules.pullback (σ F i)).map (t₀ F)) :=
    actualSingleMarkDivisorSection_pullback_isIso_off_range F 2 (σ F i) (F.prestable.disjoint hi)
  unfold actualMarkedLinePullSection
  infer_instance

private abbrev evalAt (i : Fin 3) (hi : i ≠ 2) : GlobalSections F →ₗ[R] R :=
  letI := actualTrinionFiniteMarkFrame F i hi
  actualMarkedLineAffineEvaluation (q F) (σ F i) (F.prestable.section_eq i) (t₀ F)

/-- The ordered finite-mark evaluations on the original full space of sections. -/
def actualTrinionFiniteMarkEvaluation : GlobalSections F →ₗ[R] (R × R) :=
  (evalAt F 0 (by decide)).prod (evalAt F 1 (by decide))

section ScalarChange

variable (T : Type) [CommRing T] [Algebra R T]
private abbrev r := Spec.map (CommRingCat.ofHom (algebraMap R T))
private abbrev G := cartesianStableFamily F (r T)
private abbrev f := pullback.fst (q F) (r T)
private abbrev e := actualSingleMarkDivisorLine_baseChangeIso F (r T) 2
private abbrev h := pullback.condition (f := q F) (g := r T)

private theorem evalAt_baseChange (i : Fin 3) (hi : i ≠ 2) (x : GlobalSections F) :
    evalAt (G F T) i hi (actualGroundPullbackSection (q F) (q (G F T)) (f F T)
      (h F T) (M F) (M (G F T)) (e F T).hom ⊤ x) =
        algebraMap R T (evalAt F i hi x) := by
  let : IsIso (pull (σ F i) (t₀ F)) := actualTrinionFiniteMarkFrame F i hi
  let : IsIso (pull (σ (G F T) i) (t₀ (G F T))) := actualTrinionFiniteMarkFrame (G F T) i hi
  have hCanonical : pull (f F T) (t₀ F) ≫ (e F T).hom = t₀ (G F T) := by
    change (unitPullbackIso (f F T)).inv ≫ (Scheme.Modules.pullback (f F T)).map (t₀ F) ≫
      (e F T).hom = t₀ (G F T)
    rw [actualSingleMarkDivisorSection_baseChange]
    exact (unitPullbackIso (f F T)).inv_hom_id_assoc _
  exact actualMarkedLineAffineEvaluation_baseChange (q F) (σ F i) (F.prestable.section_eq i)
    (t₀ F) (q (G F T)) (f F T) (h F T) (σ (G F T) i) ((G F T).prestable.section_eq i)
    (cartesianMarks_fst (q F) (r T) (σ F) F.prestable.section_eq i)
    (e F T) (t₀ (G F T)) hCanonical x

/-- Whole original Cartier sections retain both marked evaluations under
arbitrary affine scalar extension. -/
theorem actualTrinionFiniteMarkEvaluation_baseChange (x : GlobalSections F) :
    actualTrinionFiniteMarkEvaluation (G F T)
      (actualGroundPullbackSection (q F) (q (G F T)) (f F T) (h F T) (M F) (M (G F T))
        (e F T).hom ⊤ x) =
    Prod.map (algebraMap R T) (algebraMap R T) (actualTrinionFiniteMarkEvaluation F x) :=
  Prod.ext (evalAt_baseChange F T 0 (by decide) x) (evalAt_baseChange F T 1 (by decide) x)

end ScalarChange

end WP.AlgebraicGeometry.MarkedCurves
