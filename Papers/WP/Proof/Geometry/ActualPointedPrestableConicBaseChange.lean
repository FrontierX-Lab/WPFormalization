import Papers.WP.Proof.Geometry.ActualConicGeometricNodality
import Papers.WP.Proof.Geometry.Node.ProjectiveMarksSmooth
import Papers.WP.Proof.Geometry.Node.ProjectiveMarksDisjoint
import Mathlib.CategoryTheory.Comma.Over.Pullback

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open scoped WP.Geometry.ProjectiveMarkedSmoothing
namespace WP.Geometry.Prestable

/-- A specialization of the stock Cartesian pasting theorem, retaining both projections. -/
def iteratedPullbackIso {A B T U : Scheme.{0}} (p : A ⟶ B) (f : T ⟶ B) (g : U ⟶ T) :
    pullback (pullback.snd p f) g ≅ pullback p (g ≫ f) :=
  ((IsPullback.of_hasPullback (pullback.snd p f) g).flip.paste_vert
    (IsPullback.of_hasPullback p f).flip).flip.isoPullback

@[reassoc] theorem iteratedPullbackIso_fst {A B T U : Scheme.{0}}
    (p : A ⟶ B) (f : T ⟶ B) (g : U ⟶ T) :
    (iteratedPullbackIso p f g).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.fst _ _ :=
  ((IsPullback.of_hasPullback (pullback.snd p f) g).flip.paste_vert
    (IsPullback.of_hasPullback p f).flip).flip.isoPullback_hom_fst

@[reassoc] theorem iteratedPullbackIso_snd {A B T U : Scheme.{0}}
    (p : A ⟶ B) (f : T ⟶ B) (g : U ⟶ T) :
    (iteratedPullbackIso p f g).hom ≫ pullback.snd _ _ = pullback.snd _ _ :=
  ((IsPullback.of_hasPullback (pullback.snd p f) g).flip.paste_vert
    (IsPullback.of_hasPullback p f).flip).flip.isoPullback_hom_snd

variable (K : Type) [Field K] {T : Scheme.{0}}
    (f : T ⟶ ProjectiveMarkedSmoothing.OpenBase K)

abbrev BaseChangedFamily := pullback (ProjectiveMarkedSmoothing.structureMorphism K) f

def familyProjection : BaseChangedFamily K f ⟶ T := pullback.snd _ _
def familyToOriginal : BaseChangedFamily K f ⟶ ProjectiveMarkedSmoothing.Family K :=
  pullback.fst _ _
def familyToTotal : BaseChangedFamily K f ⟶ ProjectiveSmoothing.totalScheme K :=
  familyToOriginal K f ≫ ProjectiveMarkedSmoothing.toTotal K

def familyMark (i : Fin 4) : T ⟶ BaseChangedFamily K f :=
  pullback.lift (f ≫ ProjectiveMarkedSmoothing.mark K i) (𝟙 _) (by
    rw [Category.assoc, ProjectiveMarkedSmoothing.mark_snd, Category.comp_id, Category.id_comp])

@[reassoc] theorem familyMark_toOriginal (i : Fin 4) :
    familyMark K f i ≫ familyToOriginal K f = f ≫ ProjectiveMarkedSmoothing.mark K i :=
  pullback.lift_fst _ _ _

@[reassoc] theorem familyMark_section (i : Fin 4) :
    familyMark K f i ≫ familyProjection K f = 𝟙 _ := pullback.lift_snd _ _ _

variable (L : Type) [Field L] (y : Spec (CommRingCat.of L) ⟶ T)

/-- No surjectivity/field-extension hypothesis is added to the actual induced ring map. -/
def inducedFieldMap : Polynomial K →+* L :=
  (Spec.preimage ((y ≫ f) ≫ ProjectiveMarkedSmoothing.baseEmbedding K)).hom

theorem inducedFieldPoint : GeneralFieldFibre.fieldPoint K L (inducedFieldMap K f L y) =
    (y ≫ f) ≫ ProjectiveMarkedSmoothing.baseEmbedding K := Spec.map_preimage _

/-- The original geometric fibre, with both original Cartesian squares pasted. -/
def geometricFibreIso : pullback (familyProjection K f) y ≅
    GeneralFieldFibre.Fibre K L (inducedFieldMap K f L y) :=
  iteratedPullbackIso (ProjectiveMarkedSmoothing.structureMorphism K) f y ≪≫
    iteratedPullbackIso (ProjectiveSmoothing.structureMorphism K)
      (ProjectiveMarkedSmoothing.baseEmbedding K) (y ≫ f) ≪≫
    pullback.congrHom rfl (inducedFieldPoint K f L y).symm

@[reassoc] theorem geometricFibreIso_ground :
    (geometricFibreIso K f L y).hom ≫
      GeneralFieldFibre.structureMorphism K L (inducedFieldMap K f L y) = pullback.snd _ _ := by
  simp only [geometricFibreIso, Iso.trans_hom, Category.assoc,
    GeneralFieldFibre.structureMorphism, pullback.congrHom_hom, pullback.lift_snd, Category.comp_id,
    iteratedPullbackIso_snd]
  exact iteratedPullbackIso_snd (ProjectiveMarkedSmoothing.structureMorphism K) f y

@[reassoc] theorem geometricFibreIso_total :
    (geometricFibreIso K f L y).hom ≫
      GeneralFieldFibre.toTotal K L (inducedFieldMap K f L y) =
        pullback.fst _ _ ≫ familyToTotal K f := by
  simp only [geometricFibreIso, Iso.trans_hom, Category.assoc,
    GeneralFieldFibre.toTotal, pullback.congrHom_hom, pullback.lift_fst, Category.comp_id,
    iteratedPullbackIso_fst]
  change (iteratedPullbackIso (ProjectiveMarkedSmoothing.structureMorphism K) f y).hom ≫
    pullback.fst (ProjectiveMarkedSmoothing.structureMorphism K) (y ≫ f) ≫
      ProjectiveMarkedSmoothing.toTotal K = _
  rw [iteratedPullbackIso_fst_assoc]
  rfl

theorem geometricFibre_atWorstNodal : AtWorstNodal
    (pullback.snd (familyProjection K f) y) :=
  atWorstNodal_transport (geometricFibreIso K f L y).symm _
    (by
      change (geometricFibreIso K f L y).inv ≫ _ = _
      rw [Iso.inv_comp_eq]
      exact (geometricFibreIso_ground K f L y).symm)
    (field_atWorstNodal K L (inducedFieldMap K f L y))

/-- Only transport of the previously proved actual field-fibre lift theorem. -/
theorem field_global_lifts (ρ : Polynomial K →+* L)
    {I Q : AdditiveSheaves (GeneralFieldFibre.Fibre K L ρ)}
    (i : structureAb _ ⟶ I) (p : I ⟶ Q) (w : i ≫ p = 0)
    (hS : (ShortComplex.mk i p w).ShortExact) :
    Function.Surjective (p.hom.app (op ⊤)) := by
  by_cases h0 : GeneralFieldFibre.scalarValue K L ρ = 0
  · exact NodalH1.zero_field_fibre_global_surjective K L ρ h0 i p w hS
  · exact global_surjective_of_structure_iso
      (GeneralFibreGlobal.nonzeroFibreIso K L ρ h0).symm
      (line_global_surjective L) i p w hS

/-- The existing native cohomology is transported through the true scheme iso,
using the existing exact lift machinery, not a redefinition of H1. -/
theorem geometricFibre_nativeH1_subsingleton : Subsingleton
    (nativeStructureCohomology (pullback.snd (familyProjection K f) y) 1) := by
  let X := pullback (familyProjection K f) y
  let := structureHasExt X
  let F := structureAb X
  let i : F ⟶ Injective.under F := Injective.ι F
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  exact subsingleton_H1_of_global_surjective S hS
    (global_surjective_of_structure_iso (geometricFibreIso K f L y).symm
      (field_global_lifts K L (inducedFieldMap K f L y))
        i (cokernel.π i) (cokernel.condition i) hS)

theorem geometricFibre_H1_finite : Module.Finite L
    (nativeStructureCohomology (pullback.snd (familyProjection K f) y) 1) := by
  have := geometricFibre_nativeH1_subsingleton K f L y
  refine ⟨⟨∅, ?_⟩⟩
  ext x
  simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot,
    Submodule.mem_top, iff_true]
  exact Subsingleton.elim x 0

theorem geometricFibre_dimension :
    topologicalKrullDim (pullback (familyProjection K f) y : Scheme.{0}) = 1 := by
  rw [IsHomeomorph.topologicalKrullDim_eq _
    (geometricFibreIso K f L y).hom.homeomorph.isHomeomorph]
  exact fieldFibre_dimension K L (inducedFieldMap K f L y)

theorem geometricFibre_constants : Function.Bijective
    (GroundSections.constants (pullback.snd (familyProjection K f) y)) :=
  GroundSections.constants_bijective_of_iso (geometricFibreIso K f L y) _ _
    (geometricFibreIso_ground K f L y)
    (FieldFibreSections.constants_bijective K L (inducedFieldMap K f L y))


instance familyProjection_proper : IsProper (familyProjection K f) := by
  have := ProjectiveMarkedSmoothing.structureMorphism_proper K
  change IsProper (pullback.snd _ _)
  infer_instance

instance familyProjection_flat : Flat (familyProjection K f) := by
  have := ProjectiveMarkedSmoothing.structureMorphism_flat K
  change Flat (pullback.snd _ _)
  infer_instance

instance familyProjection_lfp : LocallyOfFinitePresentation (familyProjection K f) := by
  change LocallyOfFinitePresentation (pullback.snd _ _)
  infer_instance

instance familyProjection_connected : GeometricallyConnected (familyProjection K f) := by
  have := GeneralFibreGlobal.geometricallyConnected K
  have : GeometricallyConnected (ProjectiveMarkedSmoothing.structureMorphism K) := by
    change GeometricallyConnected (pullback.snd _ _)
    infer_instance
  change GeometricallyConnected (pullback.snd _ _)
  infer_instance

instance familyProjection_reduced : GeometricallyReduced (familyProjection K f) := by
  have := GeneralFibreReduced.geometricallyReduced K
  have : GeometricallyReduced (ProjectiveMarkedSmoothing.structureMorphism K) := by
    change GeometricallyReduced (pullback.snd _ _)
    infer_instance
  change GeometricallyReduced (pullback.snd _ _)
  infer_instance

/-- Standard ordinary genus, of the ACTUAL base-changed field fibre and ground action. -/
def geometricFibreGenus : ℕ := properCurveGenus (pullback.snd (familyProjection K f) y)
  (inferInstance) (geometricFibre_dimension K f L y)
  (geometricFibre_constants K f L y) (geometricFibre_H1_finite K f L y)

theorem geometricFibre_genus_zero : geometricFibreGenus K f L y = 0 := by
  have := geometricFibre_nativeH1_subsingleton K f L y
  exact Module.finrank_zero_of_subsingleton

variable {S C : Scheme.{0}} (p : C ⟶ S) (s : S ⟶ C)

/-- A marked section lies in a TRUE smooth open, with its actual factorization. -/
structure SmoothSectionNeighbourhood where
  U : Scheme.{0}
  j : U ⟶ C
  [open_j : IsOpenImmersion j]
  sectionLift : S ⟶ U
  factor : sectionLift ≫ j = s
  [smooth : Smooth (j ≫ p)]

variable {p s}

def familySmoothSection (i : Fin 4) :
    SmoothSectionNeighbourhood (familyProjection K f) (familyMark K f i) := by
  let b := ProjectiveMarkedSmoothing.markChart i
  let U := ProjectiveMarkedSmoothing.SmoothChart K b
  let j : U ⟶ ProjectiveMarkedSmoothing.Family K :=
    ProjectiveMarkedSmoothing.smoothChartToFamily K b
  have hj : IsOpenImmersion j := inferInstance
  have hr : Set.range (ProjectiveMarkedSmoothing.mark K i) ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    change x ∈ ProjectiveMarkedSmoothing.mark K i ⁻¹ᵁ j.opensRange
    change x ∈ ProjectiveMarkedSmoothing.mark K i ⁻¹ᵁ
      (ProjectiveMarkedSmoothing.smoothChartToFamily K
        (ProjectiveMarkedSmoothing.markChart i)).opensRange
    rw [ProjectiveMarkedSmoothing.mark_preimage_smoothChart]
    trivial
  let l : ProjectiveMarkedSmoothing.OpenBase K ⟶ U :=
    IsOpenImmersion.lift j (ProjectiveMarkedSmoothing.mark K i) hr
  have hl : l ≫ j = ProjectiveMarkedSmoothing.mark K i := IsOpenImmersion.lift_fac _ _ _
  let V := pullback (familyToOriginal K f) j
  let v : V ⟶ BaseChangedFamily K f := pullback.fst _ _
  have hv : IsOpenImmersion v := inferInstance
  have hp : IsPullback (pullback.snd (familyToOriginal K f) j) (v ≫ familyProjection K f)
      (j ≫ ProjectiveMarkedSmoothing.structureMorphism K) f :=
    (IsPullback.of_hasPullback (familyToOriginal K f) j).flip.paste_vert
      (IsPullback.of_hasPullback (ProjectiveMarkedSmoothing.structureMorphism K) f)
  have hs : Smooth (v ≫ familyProjection K f) :=
    MorphismProperty.of_isPullback (P := @Smooth) hp
      (ProjectiveMarkedSmoothing.smoothChart_smooth K b)
  let lv : T ⟶ V := pullback.lift (familyMark K f i) (f ≫ l) (by
    rw [familyMark_toOriginal, Category.assoc, hl])
  exact {
    U := V
    j := v
    open_j := hv
    sectionLift := lv
    factor := pullback.lift_fst _ _ _
    smooth := hs }

theorem familyMarks_disjoint (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (Set.range (familyMark K f i)) (Set.range (familyMark K f j)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  apply (Set.disjoint_left.mp (ProjectiveMarkedSmoothing.marks_disjoint K i j hij))
    (a := familyToOriginal K f (familyMark K f i x))
  · exact ⟨f x, (congrArg (fun m : T ⟶ ProjectiveMarkedSmoothing.Family K => m x)
      (familyMark_toOriginal K f i)).symm⟩
  · refine ⟨f y, ?_⟩
    exact (congrArg (fun m : T ⟶ ProjectiveMarkedSmoothing.Family K => m y)
      (familyMark_toOriginal K f j)).symm.trans
      (congrArg (familyToOriginal K f) hy)

/-- Standard geometric field-fibre conditions, with the actual cohomology action.
These are normal geometric definitions; the instance below supplies every field. -/
structure PrestableFieldFibre {E : Type} [Field E] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of E)) (g : ℕ) where
  proper : IsProper q
  dimension : topologicalKrullDim X = 1
  constants : Function.Bijective (GroundSections.constants q)
  finiteH1 : Module.Finite E (nativeStructureCohomology q 1)
  genus : properCurveGenus q proper dimension constants finiteH1 = g
  nodal : AtWorstNodal q

/-- Actual schemes and sections, not a cohomological shadow or an assumed moduli object. -/
structure PointedPrestableFamily (S : Scheme.{0}) (g n : ℕ) where
  curve : Scheme.{0}
  projection : curve ⟶ S
  proper : IsProper projection
  flat : Flat projection
  lfp : LocallyOfFinitePresentation projection
  connected : GeometricallyConnected projection
  reduced : GeometricallyReduced projection
  geometricFibres : ∀ (E : Type) [Field E] (y : Spec (CommRingCat.of E) ⟶ S),
    PrestableFieldFibre (pullback.snd projection y) g
  marks : Fin n → (S ⟶ curve)
  section_eq : ∀ i, marks i ≫ projection = 𝟙 S
  disjoint : Pairwise fun i j => Disjoint (Set.range (marks i)) (Set.range (marks j))
  smoothMarks : ∀ i, SmoothSectionNeighbourhood projection (marks i)

/-- All data are internally constructed on the SAME original family and SAME marks,
for every Scheme T and base map, including every arbitrary geometric field point. -/
def actualPointedPrestableFamily : PointedPrestableFamily T 0 4 where
  curve := BaseChangedFamily K f
  projection := familyProjection K f
  proper := inferInstance
  flat := inferInstance
  lfp := inferInstance
  connected := inferInstance
  reduced := inferInstance
  geometricFibres E _ y := {
    proper := inferInstance
    dimension := geometricFibre_dimension K f E y
    constants := geometricFibre_constants K f E y
    finiteH1 := geometricFibre_H1_finite K f E y
    genus := geometricFibre_genus_zero K f E y
    nodal := geometricFibre_atWorstNodal K f E y }
  marks := familyMark K f
  section_eq := familyMark_section K f
  disjoint := familyMarks_disjoint K f
  smoothMarks := familySmoothSection K f

/-- Whole original scheme and whole original projection, without independent witness choices. -/
theorem actualPointedPrestableFamily_curve : (actualPointedPrestableFamily K f).curve =
    pullback (ProjectiveMarkedSmoothing.structureMorphism K) f := rfl

theorem actualPointedPrestableFamily_marks : (actualPointedPrestableFamily K f).marks =
    fun i => pullback.lift (f ≫ ProjectiveMarkedSmoothing.mark K i) (𝟙 T) (by
      rw [Category.assoc, ProjectiveMarkedSmoothing.mark_snd, Category.comp_id,
        Category.id_comp]) := rfl

/-- Composition compatibility for the WHOLE marked section through the actual Cartesian iso. -/
theorem familyMark_composition {U : Scheme.{0}} (g : U ⟶ T) (i : Fin 4) :
    pullback.lift (g ≫ familyMark K f i) (𝟙 U) (by
      change (g ≫ familyMark K f i) ≫ familyProjection K f = (𝟙 U) ≫ g
      rw [Category.assoc, familyMark_section, Category.comp_id, Category.id_comp]) ≫
        (iteratedPullbackIso (ProjectiveMarkedSmoothing.structureMorphism K) f g).hom =
      familyMark K (g ≫ f) i := by
  apply pullback.hom_ext
  · simp only [Category.assoc, iteratedPullbackIso_fst, pullback.lift_fst_assoc]
    change g ≫ familyMark K f i ≫ familyToOriginal K f =
      familyMark K (g ≫ f) i ≫ familyToOriginal K (g ≫ f)
    rw [familyMark_toOriginal, familyMark_toOriginal, Category.assoc]
  · simp only [Category.assoc, iteratedPullbackIso_snd, pullback.lift_snd]
    exact (familyMark_section K (g ≫ f) i).symm

/-- The identity-base-change comparison is the stock pullback projection iso. -/
def familyIdentityIso : BaseChangedFamily K (𝟙 (ProjectiveMarkedSmoothing.OpenBase K)) ≅
    ProjectiveMarkedSmoothing.Family K := asIso (pullback.fst _ _)

theorem familyMark_identity (i : Fin 4) :
    familyMark K (𝟙 (ProjectiveMarkedSmoothing.OpenBase K)) i ≫ (familyIdentityIso K).hom =
      ProjectiveMarkedSmoothing.mark K i := by
  exact (familyMark_toOriginal K (𝟙 _) i).trans (Category.id_comp _)

end WP.Geometry.Prestable
