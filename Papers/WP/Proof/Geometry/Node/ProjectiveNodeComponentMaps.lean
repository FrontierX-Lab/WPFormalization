import Papers.WP.Proof.Geometry.Node.ProjectiveNodeAffineChart
import Papers.WP.Proof.Geometry.Node.SplitGradedProjImmersion

/-! Two actual projective-line schemes and their coordinate quotient morphisms
into the fixed Proj(XY=0). The label false retains X and true retains Y. -/
noncomputable section
namespace WP.Geometry.ProjectiveNodeComponents
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped WP.Geometry.ProjectiveNode

variable (K : Type*) [CommRing K]

abbrev LineAmbient := MvPolynomial (Fin 2) K
abbrev lineGrading := MvPolynomial.homogeneousSubmodule (Fin 2) K
scoped instance lineGradedAlgebra : GradedAlgebra (lineGrading K) := MvPolynomial.gradedAlgebra
open scoped WP.Geometry.ProjectiveNodeComponents

abbrev projectiveLine : Scheme := Proj (lineGrading K)

def activeIndex (b : Bool) : Fin 3 := if b then 1 else 0
def killedIndex (b : Bool) : Fin 3 := if b then 0 else 1

def componentVariables (b : Bool) : Fin 3 → LineAmbient K :=
  ![if b then 0 else X 0, if b then X 0 else 0, X 1]

def sectionIndices (b : Bool) : Fin 2 → Fin 3 := ![activeIndex b, 2]

def componentProjection (b : Bool) : ProjectiveNode.CoordinateRing K →ₐ[K] LineAmbient K :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (componentVariables K b)) (by
    change ProjectiveNode.equationIdeal K ≤ RingHom.ker (MvPolynomial.aeval _).toRingHom
    rw [ProjectiveNode.equationIdeal, Ideal.span_le]
    rintro p (rfl : p = _)
    change MvPolynomial.aeval (componentVariables K b) (ProjectiveNode.equation K) = 0
    cases b <;> simp [ProjectiveNode.equation, componentVariables])

@[simp] theorem componentProjection_variable (b : Bool) (i : Fin 3) :
    componentProjection K b (ProjectiveNode.variableClass K i) = componentVariables K b i :=
  MvPolynomial.aeval_X _ _

@[simp] theorem componentProjection_active (b : Bool) :
    componentProjection K b (ProjectiveNode.variableClass K (activeIndex b)) = X 0 := by
  cases b <;> simp [activeIndex, componentVariables]

@[simp] theorem componentProjection_killed (b : Bool) :
    componentProjection K b (ProjectiveNode.variableClass K (killedIndex b)) = 0 := by
  cases b <;> simp [killedIndex, componentVariables]

@[simp] theorem componentProjection_z (b : Bool) :
    componentProjection K b (ProjectiveNode.variableClass K 2) = X 1 := by
  simp [componentVariables]

def componentSection (b : Bool) : LineAmbient K →ₐ[K] ProjectiveNode.CoordinateRing K :=
  (Ideal.Quotient.mkₐ K (ProjectiveNode.equationIdeal K)).comp
    (MvPolynomial.rename (sectionIndices b))

@[simp] theorem componentSection_X (b : Bool) (i : Fin 2) :
    componentSection K b (X i) = ProjectiveNode.variableClass K (sectionIndices b i) := by
  simp [componentSection, ProjectiveNode.variableClass]

theorem componentProjection_section (b : Bool) (p : LineAmbient K) :
    componentProjection K b (componentSection K b p) = p := by
  have hh : (componentProjection K b).comp (componentSection K b) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> cases b <;> simp [sectionIndices, activeIndex, componentVariables]
  exact AlgHom.congr_fun hh p

def projectionGraded (b : Bool) : ProjectiveNode.grading K →+*ᵍ lineGrading K where
  __ := (componentProjection K b).toRingHom
  map_mem {i} {a} ha := by
    obtain ⟨p, hp, rfl⟩ := ha
    change (MvPolynomial.aeval (componentVariables K b) p).IsHomogeneous i
    have hv : ∀ j, (componentVariables K b j).IsHomogeneous 1 := by
      intro j
      fin_cases j <;> cases b
      all_goals first
        | simpa [componentVariables] using (isHomogeneous_X K (0 : Fin 2))
        | simpa [componentVariables] using (isHomogeneous_X K (1 : Fin 2))
        | simpa [componentVariables] using (isHomogeneous_zero (Fin 2) K 1)
    simpa only [one_mul] using hp.aeval (componentVariables K b) hv

def sectionGraded (b : Bool) : lineGrading K →+*ᵍ ProjectiveNode.grading K where
  __ := (componentSection K b).toRingHom
  map_mem {_i} {p} hp :=
    ⟨MvPolynomial.rename (sectionIndices b) p, hp.rename_isHomogeneous, rfl⟩

theorem projectionGraded_section (b : Bool) (p : LineAmbient K) :
    projectionGraded K b (sectionGraded K b p) = p := componentProjection_section K b p

theorem component_relevant (b : Bool) : HomogeneousIdeal.irrelevant (lineGrading K) ≤
    (HomogeneousIdeal.irrelevant (ProjectiveNode.grading K)).map (projectionGraded K b) :=
  SplitGradedProj.relevant _ _ (projectionGraded_section K b)

def componentMorphism (b : Bool) : projectiveLine K ⟶ ProjectiveNode.conic K :=
  Proj.map (projectionGraded K b) (component_relevant K b)

theorem componentMorphism_isClosedImmersion (b : Bool) :
    IsClosedImmersion (componentMorphism K b) :=
  SplitGradedProj.map_isClosedImmersion _ _ (projectionGraded_section K b)

theorem componentMorphism_range_kernel (b : Bool) : Set.range (componentMorphism K b) =
    ProjectiveSpectrum.zeroLocus (ProjectiveNode.grading K)
      (RingHom.ker (componentProjection K b).toRingHom) :=
  SplitGradedProj.range_comap _ _ (projectionGraded_section K b)

end WP.Geometry.ProjectiveNodeComponents
