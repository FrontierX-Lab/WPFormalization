import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedAtlas
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCotangentCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCotangentRescaling

/-! The cotangent generator at infinity of both normalized charts comes from X/Y. -/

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

variable (R : Type) [CommRing R] (A B : R)

def infinityAugmentation : normalizedChartRing R A B 1 →ₐ[R] R where
  __ := normalizedMarkedEvaluation R A B
  commutes' := normalizedMarkedEvaluation_ground R A B

def infinityOpen : Spec (CommRingCat.of (normalizedChartRing R A B 1)) ⟶ projectiveCurve R A B :=
  Spec.map (CommRingCat.ofHom (normalizedChartEquiv R A B 1).toRingHom) ≫ intoCurve R A B 1

instance : IsOpenImmersion (infinityOpen R A B) := by
  let : IsIso (Spec.map (CommRingCat.ofHom (normalizedChartEquiv R A B 1).toRingHom)) :=
    (Scheme.Spec.mapIso (normalizedChartEquiv R A B 1).toCommRingCatIso.op).isIso_hom
  unfold infinityOpen intoCurve
  infer_instance

theorem infinity_factor :
    Spec.map (CommRingCat.ofHom (infinityAugmentation R A B).toRingHom) ≫ infinityOpen R A B =
      mark R A B := by
  rw [infinityOpen, mark, ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change markChartEvaluation R A B
    ((normalizedChartEquiv R A B 1).symm (normalizedChartEquiv R A B 1 a)) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

def parameterIso :
    conormal (Spec.map (CommRingCat.ofHom (infinityAugmentation R A B).toRingHom)) ≅
      unit (Spec (CommRingCat.of R)) :=
  affineSectionConormalAssociatedIso (infinityAugmentation R A B) ≪≫
    (tilde.functor (CommRingCat.of R)).mapIso
      (markedCotangentLineEquiv R A B).toModuleIso ≪≫ tildeSelf

def coeffA (b : Bool) : Polynomial ℂ := if b then 1 else Polynomial.X
def coeffB (b : Bool) : Polynomial ℂ := if b then Polynomial.X else 1

def nativeFrame (b : Bool) (i : Fin 1) :
    unit X₁ ≅ markedCotangent (normalized b).family i :=
  (stableMarkedCotangent_openChartIso (normalized b).family i
    (infinityOpen (Polynomial ℂ) (coeffA b) (coeffB b)) _
    (infinity_factor _ _ _) ≪≫ parameterIso _ _ _).symm

def frame (b : Bool) (i : Fin 1) :
    unit X₁ ≅ markedCotangent (cartesianStableFamily (normalized b).family (𝟙 X₁)) i := by
  let F := (normalized b).family
  let _ := stableMarkedCotangent_baseChangeMap_isIso F (𝟙 X₁) i
  exact framePullback (𝟙 X₁) (nativeFrame b i) ≪≫
    asIso (stableMarkedCotangent_baseChangeMap F (𝟙 X₁) i)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
