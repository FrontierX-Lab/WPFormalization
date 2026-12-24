import Papers.WP.Proof.Geometry.Node.LaurentMatchingConstants
import Papers.WP.Proof.Geometry.Node.NonzeroProjectiveLineIso
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! Constants and actual section evaluations on the fixed projective line.
All scalar actions are induced by the original scheme ground morphism. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.GroundSections
open AlgebraicGeometry CategoryTheory Polynomial Opposite
universe u
variable {K : Type u} [CommRing K] {C : Scheme.{u}}

def constants (q : C ⟶ Spec (CommRingCat.of K)) : CommRingCat.of K ⟶ Γ(C, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ q.appTop

def evaluation (p : Spec (CommRingCat.of K) ⟶ C) : Γ(C, ⊤) ⟶ CommRingCat.of K :=
  p.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom

@[instance_reducible] def groundAlgebra (q : C ⟶ Spec (CommRingCat.of K)) : Algebra K Γ(C, ⊤) :=
  (constants q).hom.toAlgebra

theorem constants_evaluation (q : C ⟶ Spec (CommRingCat.of K))
    (p : Spec (CommRingCat.of K) ⟶ C) (hp : p ≫ q = 𝟙 _) :
    constants q ≫ evaluation p = 𝟙 _ := by
  rw [constants, evaluation, Category.assoc, ← Category.assoc q.appTop,
    ← Scheme.Hom.comp_appTop, hp, Scheme.Hom.id_appTop, Category.id_comp,
    Iso.inv_hom_id]

def sectionMorphism (q : C ⟶ Spec (CommRingCat.of K)) (s : Γ(C, ⊤)) :
    C ⟶ Spec (CommRingCat.of (Polynomial K)) :=
  ΓSpec.adjunction.homEquiv C (op (CommRingCat.of (Polynomial K)))
    (CommRingCat.ofHom (Polynomial.eval₂RingHom (constants q).hom s)).op

theorem sectionMorphism_coordinates (q : C ⟶ Spec (CommRingCat.of K)) (s : Γ(C, ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv ≫
      (sectionMorphism q s).appTop =
        CommRingCat.ofHom (Polynomial.eval₂RingHom (constants q).hom s) :=
  ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _

theorem sectionMorphism_ground (q : C ⟶ Spec (CommRingCat.of K)) (s : Γ(C, ⊤)) :
    sectionMorphism q s ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) = q := by
  apply ext_to_Spec
  rw [Scheme.Γ_map_op, Scheme.Γ_map_op, Scheme.Hom.comp_appTop]
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
    sectionMorphism_coordinates]
  change CommRingCat.ofHom ((Polynomial.eval₂RingHom (constants q).hom s).comp Polynomial.C) = constants q
  ext a
  exact Polynomial.eval₂_C _ _

theorem sectionMorphism_comp {D : Scheme.{u}} (f : D ⟶ C)
    (q : C ⟶ Spec (CommRingCat.of K)) (s : Γ(C, ⊤)) :
    f ≫ sectionMorphism q s = sectionMorphism (f ≫ q) (f.appTop s) := by
  apply ext_to_Spec
  rw [Scheme.Γ_map_op, Scheme.Γ_map_op, Scheme.Hom.comp_appTop, ← Category.assoc,
    sectionMorphism_coordinates, sectionMorphism_coordinates]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    change f.appTop.hom (Polynomial.eval₂ (constants q).hom s (Polynomial.C a)) =
      Polynomial.eval₂ (constants (f ≫ q)).hom (f.appTop s) (Polynomial.C a)
    rw [Polynomial.eval₂_C, Polynomial.eval₂_C]
    rfl
  · change f.appTop.hom (Polynomial.eval₂ (constants q).hom s Polynomial.X) =
      Polynomial.eval₂ (constants (f ≫ q)).hom (f.appTop s) Polynomial.X
    rw [Polynomial.eval₂_X, Polynomial.eval₂_X]

theorem sectionMorphism_injective (q : C ⟶ Spec (CommRingCat.of K)) :
    Function.Injective (sectionMorphism q) := by
  intro s t h
  have hh := congrArg (fun f : C ⟶ Spec (CommRingCat.of (Polynomial K)) =>
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv ≫ f.appTop).hom Polynomial.X) h
  rw [sectionMorphism_coordinates, sectionMorphism_coordinates] at hh
  change Polynomial.eval₂ (constants q).hom s Polynomial.X =
    Polynomial.eval₂ (constants q).hom t Polynomial.X at hh
  simpa only [Polynomial.eval₂_X] using hh

def constantsEquiv (q : C ⟶ Spec (CommRingCat.of K))
    (h : Function.Bijective (constants q)) :
    letI := groundAlgebra q; K ≃ₐ[K] Γ(C, ⊤) :=
  letI := groundAlgebra q
  AlgEquiv.ofBijective (Algebra.ofId K Γ(C, ⊤)) h

theorem constantsEquiv_apply (q : C ⟶ Spec (CommRingCat.of K))
    (h : Function.Bijective (constants q)) (a : K) : constantsEquiv q h a = constants q a := rfl

theorem evaluation_eq_symm (q : C ⟶ Spec (CommRingCat.of K))
    (h : Function.Bijective (constants q)) (p : Spec (CommRingCat.of K) ⟶ C)
    (hp : p ≫ q = 𝟙 _) (s : Γ(C, ⊤)) :
    letI := groundAlgebra q; evaluation p s = (constantsEquiv q h).symm s := by
  letI := groundAlgebra q
  obtain ⟨a, rfl⟩ := h.surjective s
  have he := congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of K => f a)
    (constants_evaluation q p hp)
  change evaluation p (constants q a) = a at he
  rw [he]
  exact ((constantsEquiv q h).symm_apply_apply a).symm

theorem constants_naturality {D : Scheme.{u}} (f : D ⟶ C)
    (q : C ⟶ Spec (CommRingCat.of K)) : constants q ≫ f.appTop = constants (f ≫ q) := by
  rw [constants, constants, Scheme.Hom.comp_appTop, Category.assoc]

theorem constants_bijective_of_iso {D : Scheme.{u}} (e : C ≅ D)
    (qC : C ⟶ Spec (CommRingCat.of K)) (qD : D ⟶ Spec (CommRingCat.of K))
    (he : e.hom ≫ qD = qC) (hD : Function.Bijective (constants qD)) :
    Function.Bijective (constants qC) := by
  have h := constants_naturality e.hom qD
  rw [he] at h
  rw [← h]
  exact (ConcreteCategory.bijective_of_isIso e.hom.appTop).comp hD

end WP.Geometry.GroundSections

namespace WP.Geometry.ProjectiveLineSections
open AlgebraicGeometry CategoryTheory Polynomial
open ProjectiveNodeComponents ProjectiveLineSpecialPoints NonzeroProjectiveLine
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
variable (K : Type*) [Field K]

def chartSection (s : Γ(projectiveLine K, ⊤)) (b : Bool) : Polynomial K :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).hom ((linePolynomialChart K b).appTop s)

theorem chartSection_matching (s : Γ(projectiveLine K, ⊤)) :
    LaurentPolynomial.invert (chartSection K s false).toLaurent =
      (chartSection K s true).toLaurent := by
  have h := congrArg (fun f : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶ projectiveLine K =>
    (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial K))).hom (f.appTop s)) (lineLaurent_square K)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
  have hn := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (lineLaurentPolynomial K false))
  have hp := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (lineLaurentPolynomial K true))
  have hn' := congrArg (fun f : Γ(Spec (CommRingCat.of (Polynomial K)), ⊤) ⟶
      CommRingCat.of (LaurentPolynomial K) => f ((linePolynomialChart K false).appTop s)) hn
  have hp' := congrArg (fun f : Γ(Spec (CommRingCat.of (Polynomial K)), ⊤) ⟶
      CommRingCat.of (LaurentPolynomial K) => f ((linePolynomialChart K true).appTop s)) hp
  simp only [ConcreteCategory.comp_apply] at hn' hp'
  rw [hn', hp'] at h
  change lineLaurentPolynomial K false (chartSection K s false) =
    lineLaurentPolynomial K true (chartSection K s true) at h
  rw [lineLaurent_negative, lineLaurent_positive] at h
  change LaurentPolynomial.invert (algebraMap (Polynomial K) (LaurentPolynomial K)
    (chartSection K s false)) = algebraMap (Polynomial K) (LaurentPolynomial K)
      (chartSection K s true) at h
  simpa only [LaurentPolynomial.algebraMap_eq_toLaurent] using h

theorem affineZero_ground : affinePoint K 0 ≫ lineStructureMorphism K = 𝟙 _ := by
  change (Spec.map _ ≫ linePolynomialChart K false) ≫ _ = _
  rw [Category.assoc, linePolynomialChart_ground K false]
  rw [← Spec.map_comp, ← Spec.map_id (CommRingCat.of K)]
  congr 1
  ext a
  exact (Polynomial.aeval (0 : K)).commutes a

theorem constants_bijective : Function.Bijective
    (GroundSections.constants (lineStructureMorphism K)) := by
  constructor
  · have h := GroundSections.constants_evaluation (lineStructureMorphism K) (affinePoint K 0)
      (affineZero_ground K)
    intro a b hab
    have hh := congrArg (GroundSections.evaluation (affinePoint K 0)) hab
    change (GroundSections.constants (lineStructureMorphism K) ≫
      GroundSections.evaluation (affinePoint K 0)) a =
        (GroundSections.constants (lineStructureMorphism K) ≫
          GroundSections.evaluation (affinePoint K 0)) b at hh
    rw [h] at hh
    exact hh
  · intro s
    obtain ⟨a, ha, _⟩ := LaurentMatching.existsUnique_constants _ _ (chartSection_matching K s)
    refine ⟨a, ?_⟩
    apply (lineTwoChartCover K).ext_elem
    intro b
    change (linePolynomialChart K b).appTop _ = (linePolynomialChart K b).appTop s
    apply (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).commRingCatIsoToRingEquiv.injective
    change chartSection K (GroundSections.constants (lineStructureMorphism K) a) b = chartSection K s b
    have hbase := linePolynomialChart_ground K b
    have hbase' := congrArg (fun f : Spec (CommRingCat.of (Polynomial K)) ⟶ Spec (CommRingCat.of K) =>
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).hom
        (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv a))) hbase
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hbase'
    change chartSection K (GroundSections.constants (lineStructureMorphism K) a) b = _ at hbase'
    rw [hbase']
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
    simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
    cases b
    · exact ha.1.symm
    · exact ha.2.symm

def globalSectionsEquiv :
    letI := GroundSections.groundAlgebra (lineStructureMorphism K)
    K ≃ₐ[K] Γ(projectiveLine K, ⊤) :=
  GroundSections.constantsEquiv _ (constants_bijective K)

theorem globalSectionsEquiv_evaluation (s : Γ(projectiveLine K, ⊤)) :
    letI := GroundSections.groundAlgebra (lineStructureMorphism K)
    GroundSections.evaluation (affinePoint K 0) s = (globalSectionsEquiv K).symm s :=
  GroundSections.evaluation_eq_symm _ (constants_bijective K) _ (affineZero_ground K) s
end WP.Geometry.ProjectiveLineSections
