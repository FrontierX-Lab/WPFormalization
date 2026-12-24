import Papers.WP.Proof.Geometry.Node.ProjectiveZeroSpecialization

/-! The old conic maps to the unchanged family by actual Proj specialization.
Its literal categorical pullback comparison has both canonical projections. -/
noncomputable section
namespace WP.Geometry.ProjectiveZeroFiber
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open scoped WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveNode
variable (K : Type*) [CommRing K]

def specializationMorphism : ProjectiveNode.conic K ⟶ ProjectiveSmoothing.totalScheme K :=
  Proj.map (specializationGraded K) (specialization_relevant K)

def zeroPoint : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (ProjectiveSmoothing.Base K)) :=
  Spec.map (CommRingCat.ofHom (NodeAlgebra.atOrigin K).toRingHom)

abbrev FamilyChartRing (i : Fin 3) :=
  Away (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K i)
abbrev SpecialChartRing (i : Fin 3) :=
  Away (ProjectiveNode.grading K) (ProjectiveNode.variableClass K i)

def chartSpecialization (i : Fin 3) : FamilyChartRing K i →+* SpecialChartRing K i :=
  HomogeneousLocalization.map (specializationGraded K) (by
    rintro a ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    change ProjectiveNode.variableClass K i ^ n =
      specializationGraded K (ProjectiveSmoothing.variableClass K i ^ n)
    rw [map_pow]
    exact congrArg (fun a => a ^ n) (specialization_variable K i).symm)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[reassoc] theorem chartSpecialization_square (i : Fin 3) :
    Proj.awayι (ProjectiveNode.grading K) (ProjectiveNode.variableClass K i)
      (ProjectiveNode.variableClass_degree_one K i) Nat.zero_lt_one ≫ specializationMorphism K =
    Spec.map (CommRingCat.ofHom (chartSpecialization K i)) ≫
      Proj.awayι (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K i)
        (ProjectiveSmoothing.variableClass_degree_one K i) Nat.zero_lt_one := by
  have h := Proj.awayι_comp_map (specializationGraded K) (specialization_relevant K)
    Nat.zero_lt_one (ProjectiveSmoothing.variableClass K i)
      (ProjectiveSmoothing.variableClass_degree_one K i)
  have natural (t : SpecialRing K)
      (ht : specializationGraded K (ProjectiveSmoothing.variableClass K i) = t) :
      Proj.awayι (ProjectiveNode.grading K) t
        (ht ▸ (specializationGraded K).map_mem (ProjectiveSmoothing.variableClass_degree_one K i))
          Nat.zero_lt_one ≫ specializationMorphism K =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map (specializationGraded K)
        (P := Submonoid.powers (ProjectiveSmoothing.variableClass K i))
        (Q := Submonoid.powers t) (by
          rintro a ⟨n, rfl⟩
          refine ⟨n, ?_⟩
          rw [map_pow, ht]))) ≫
        Proj.awayι (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K i)
          (ProjectiveSmoothing.variableClass_degree_one K i) Nat.zero_lt_one := by
    subst t
    exact h
  exact natural _ (specialization_variable K i)

def familyChartGround (i : Fin 3) : ProjectiveSmoothing.Base K →+* FamilyChartRing K i :=
  (fromZeroRingHom (ProjectiveSmoothing.grading K) _).comp
    (algebraMap (ProjectiveSmoothing.Base K) (ProjectiveSmoothing.grading K 0))
def specialChartGround (i : Fin 3) : K →+* SpecialChartRing K i :=
  (fromZeroRingHom (ProjectiveNode.grading K) _).comp
    (algebraMap K (ProjectiveNode.grading K 0))

theorem chartSpecialization_ground (i : Fin 3) (p : ProjectiveSmoothing.Base K) :
    chartSpecialization K i (familyChartGround K i p) =
      specialChartGround K i (NodeAlgebra.atOrigin K p) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk
    (specialization K (algebraMap (ProjectiveSmoothing.Base K) (FamilyRing K) p))
    ⟨specialization K (ProjectiveSmoothing.variableClass K i ^ 0), _⟩ =
    Localization.mk (algebraMap K (SpecialRing K) (NodeAlgebra.atOrigin K p))
      ⟨ProjectiveNode.variableClass K i ^ 0, _⟩
  simp only [specialization_ground, pow_zero, map_one]

@[reassoc] theorem familyAway_base (i : Fin 3) :
    Proj.awayι (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K i)
      (ProjectiveSmoothing.variableClass_degree_one K i) Nat.zero_lt_one ≫
        ProjectiveSmoothing.structureMorphism K =
      Spec.map (CommRingCat.ofHom (familyChartGround K i)) := by
  rw [ProjectiveSmoothing.structureMorphism, ← Category.assoc, Proj.awayι_toSpecZero,
    ← Spec.map_comp]
  rfl

@[reassoc] theorem specialAway_base (i : Fin 3) :
    Proj.awayι (ProjectiveNode.grading K) (ProjectiveNode.variableClass K i)
      (ProjectiveNode.variableClass_degree_one K i) Nat.zero_lt_one ≫
        ProjectiveNode.structureMorphism K =
      Spec.map (CommRingCat.ofHom (specialChartGround K i)) := by
  rw [ProjectiveNode.structureMorphism, ← Category.assoc, Proj.awayι_toSpecZero,
    ← Spec.map_comp]
  rfl

@[reassoc] theorem specializationMorphism_base :
    specializationMorphism K ≫ ProjectiveSmoothing.structureMorphism K =
      ProjectiveNode.structureMorphism K ≫ zeroPoint K := by
  let U := Proj.affineOpenCoverOfIrrelevantLESpan (ProjectiveNode.grading K)
    (ProjectiveNode.variableClass K) (fun i => ProjectiveNode.variableClass_degree_one K i)
      (fun _ => Nat.zero_lt_one) (special_irrelevant_le_variables K)
  apply U.openCover.hom_ext
  intro i
  change Fin 3 at i
  change Proj.awayι (ProjectiveNode.grading K) (ProjectiveNode.variableClass K i)
    (ProjectiveNode.variableClass_degree_one K i) Nat.zero_lt_one ≫
      specializationMorphism K ≫ ProjectiveSmoothing.structureMorphism K =
    Proj.awayι (ProjectiveNode.grading K) (ProjectiveNode.variableClass K i)
      (ProjectiveNode.variableClass_degree_one K i) Nat.zero_lt_one ≫
        ProjectiveNode.structureMorphism K ≫ zeroPoint K
  rw [chartSpecialization_square_assoc, familyAway_base, ← Category.assoc,
    specialAway_base, zeroPoint, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  exact chartSpecialization_ground K i p

abbrev ZeroFiber := pullback (ProjectiveSmoothing.structureMorphism K) (zeroPoint K)

def comparison : ProjectiveNode.conic K ⟶ ZeroFiber K :=
  pullback.lift (specializationMorphism K) (ProjectiveNode.structureMorphism K)
    (specializationMorphism_base K)

@[reassoc] theorem comparison_fst : comparison K ≫
    pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K) =
      specializationMorphism K := pullback.lift_fst _ _ _

@[reassoc] theorem comparison_snd : comparison K ≫
    pullback.snd (ProjectiveSmoothing.structureMorphism K) (zeroPoint K) =
      ProjectiveNode.structureMorphism K := pullback.lift_snd _ _ _

@[reassoc] theorem comparison_ground : comparison K ≫
    pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K) ≫
      ProjectiveSmoothing.groundMorphism K = ProjectiveNode.structureMorphism K := by
  rw [comparison_fst_assoc, ProjectiveSmoothing.groundMorphism, specializationMorphism_base_assoc,
    zeroPoint, ← Spec.map_comp]
  have h : CommRingCat.ofHom (algebraMap K (ProjectiveSmoothing.Base K)) ≫
      CommRingCat.ofHom (NodeAlgebra.atOrigin K).toRingHom = 𝟙 (CommRingCat.of K) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact (NodeAlgebra.atOrigin K).commutes c
  rw [h, Spec.map_id, Category.comp_id]

end WP.Geometry.ProjectiveZeroFiber
