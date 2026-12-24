import Papers.WP.Proof.Geometry.Node.ProjectiveZeroZSquare
import Papers.WP.Proof.Geometry.Node.NonzeroFibreScheme

/-! Literal categorical scalar fibres of the unchanged projective smoothing,
and their genuine Z-chart pullbacks to the original affine XY family. -/
noncomputable section
namespace WP.Geometry.ProjectiveScalarFibre
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Polynomial.Bivariate WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveZeroFiber
variable (K : Type*) [Field K] (c : K)

def scalarPoint : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (Polynomial K)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval c : Polynomial K →ₐ[K] K).toRingHom)

abbrev Fibre := pullback (ProjectiveSmoothing.structureMorphism K) (scalarPoint K c)
def toTotal : Fibre K c ⟶ ProjectiveSmoothing.totalScheme K := pullback.fst _ _
def structureMorphism : Fibre K c ⟶ Spec (CommRingCat.of K) := pullback.snd _ _

@[reassoc] theorem base_square : toTotal K c ≫ ProjectiveSmoothing.structureMorphism K =
    structureMorphism K c ≫ scalarPoint K c := pullback.condition

@[reassoc] theorem scalarPoint_ground : scalarPoint K c ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) = 𝟙 _ := by
  rw [scalarPoint, ← Spec.map_comp]
  have h : CommRingCat.ofHom (algebraMap K (Polynomial K)) ≫
      CommRingCat.ofHom (Polynomial.aeval c : Polynomial K →ₐ[K] K).toRingHom =
        𝟙 (CommRingCat.of K) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (Polynomial.aeval c : Polynomial K →ₐ[K] K).commutes a
  rw [h, Spec.map_id]

@[reassoc] theorem ground_square : toTotal K c ≫ ProjectiveSmoothing.groundMorphism K =
    structureMorphism K c := by
  rw [ProjectiveSmoothing.groundMorphism, base_square_assoc,
    scalarPoint_ground, Category.comp_id]

abbrev ZChart := pullback (toTotal K c) (ProjectiveZeroFiber.familyZEmbedding K)
def zToFibre : ZChart K c ⟶ Fibre K c := pullback.fst _ _
def zToPlane : ZChart K c ⟶ Spec (CommRingCat.of K[X][Y]) := pullback.snd _ _

@[reassoc] theorem zChart_square : zToFibre K c ≫ toTotal K c =
    zToPlane K c ≫ ProjectiveZeroFiber.familyZEmbedding K := pullback.condition

theorem zChart_isPullback : IsPullback (zToPlane K c)
    (zToFibre K c ≫ structureMorphism K c) (NodeSmoothing.smoothingMorphism K)
      (scalarPoint K c) := by
  have h := (IsPullback.of_hasPullback (toTotal K c)
    (ProjectiveZeroFiber.familyZEmbedding K)).flip.paste_vert
      (IsPullback.of_hasPullback (ProjectiveSmoothing.structureMorphism K) (scalarPoint K c))
  change IsPullback (zToPlane K c) (zToFibre K c ≫ structureMorphism K c)
    (ProjectiveZeroFiber.familyZEmbedding K ≫ ProjectiveSmoothing.structureMorphism K)
      (scalarPoint K c) at h
  rw [ProjectiveZeroFiber.familyZEmbedding_base] at h
  exact h

def zChartAffineFibreIso : ZChart K c ≅ NodeFibreAt.SchemeFibreAt K c :=
  (zChart_isPullback K c).isoPullback

@[reassoc] theorem zChartAffineFibreIso_hom_fst : (zChartAffineFibreIso K c).hom ≫
    pullback.fst (NodeSmoothing.smoothingMorphism K) (NodeFibreAt.scalarMorphism K c) =
      zToPlane K c := (zChart_isPullback K c).isoPullback_hom_fst

@[reassoc] theorem zChartAffineFibreIso_hom_snd : (zChartAffineFibreIso K c).hom ≫
    pullback.snd (NodeSmoothing.smoothingMorphism K) (NodeFibreAt.scalarMorphism K c) =
      zToFibre K c ≫ structureMorphism K c := (zChart_isPullback K c).isoPullback_hom_snd

def zChartLaurentIso (hc : c ≠ 0) :
    ZChart K c ≅ Spec (CommRingCat.of (LaurentPolynomial K)) :=
  zChartAffineFibreIso K c ≪≫ NodeFibreAt.nonzeroFibreSpecIso K c hc

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[reassoc] theorem zChartLaurentIso_inv_plane (hc : c ≠ 0) :
    (zChartLaurentIso K c hc).inv ≫ zToPlane K c =
      Spec.map (CommRingCat.ofHom (NodeFibreAt.planeLaurentHom K c hc).toRingHom) := by
  rw [zChartLaurentIso, Iso.trans_inv, Category.assoc,
    ← zChartAffineFibreIso_hom_fst, Iso.inv_hom_id_assoc]
  exact NodeFibreAt.nonzeroFibreSpecIso_inv_fst K c hc

@[reassoc] theorem zChartLaurentIso_inv_ground (hc : c ≠ 0) :
    (zChartLaurentIso K c hc).inv ≫ zToFibre K c ≫ structureMorphism K c =
      Spec.map (CommRingCat.ofHom (algebraMap K (LaurentPolynomial K))) := by
  rw [zChartLaurentIso, Iso.trans_inv, Category.assoc,
    ← zChartAffineFibreIso_hom_snd, Iso.inv_hom_id_assoc]
  exact NodeFibreAt.nonzeroFibreSpecIso_inv_snd K c hc

theorem zChart_smooth (hc : c ≠ 0) : Smooth (zToFibre K c ≫ structureMorphism K c) := by
  rw [← zChartAffineFibreIso_hom_snd]
  let : Smooth (pullback.snd (NodeSmoothing.smoothingMorphism K)
      (NodeFibreAt.scalarMorphism K c)) := NodeFibreAt.nonzeroFibre_smooth K c hc
  infer_instance

end WP.Geometry.ProjectiveScalarFibre
