import Papers.WP.Proof.Geometry.Node.ProjectiveComponentInfinityPoints
import Papers.WP.Proof.Geometry.Node.ProjectiveZeroFibreIso
import Papers.WP.Proof.Geometry.Node.ProjectiveMarkedOpenBase

/-! The original four sections at T=0, through the literal fibre and the fixed
zeroFibreIso, are the same component points ∞ and 1, with original K/base maps. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ProjectiveZeroMarkedPoints
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ProjectiveNodeComponents ProjectiveLineSpecialPoints ProjectiveSmoothingSections
open scoped Polynomial.Bivariate WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveZeroFiber
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
variable (K : Type*) [Field K]

def infinityLabel (b : Bool) : Fin 4 := if b then 1 else 0
def movingLabel (b : Bool) : Fin 4 := if b then 2 else 3

def zeroMark (i : Fin 4) : Spec (CommRingCat.of K) ⟶ ProjectiveZeroFiber.ZeroFiber K :=
  pullback.lift (ProjectiveZeroFiber.zeroPoint K ≫ fourSections K i) (𝟙 _) (by
    rw [Category.assoc, fourSections_base, Category.comp_id, Category.id_comp])

@[reassoc] theorem zeroMark_fst (i : Fin 4) : zeroMark K i ≫
    pullback.fst (ProjectiveSmoothing.structureMorphism K) (ProjectiveZeroFiber.zeroPoint K) =
      ProjectiveZeroFiber.zeroPoint K ≫ fourSections K i := pullback.lift_fst _ _ _

@[reassoc] theorem zeroMark_snd (i : Fin 4) : zeroMark K i ≫
    pullback.snd (ProjectiveSmoothing.structureMorphism K) (ProjectiveZeroFiber.zeroPoint K) = 𝟙 _ :=
  pullback.lift_snd _ _ _

def conicMark (i : Fin 4) : Spec (CommRingCat.of K) ⟶ ProjectiveNode.conic K :=
  zeroMark K i ≫ (ProjectiveZeroFiber.zeroFibreIso K).inv

@[reassoc] theorem conicMark_specialization (i : Fin 4) : conicMark K i ≫
    ProjectiveZeroFiber.specializationMorphism K = ProjectiveZeroFiber.zeroPoint K ≫ fourSections K i := by
  rw [conicMark, Category.assoc, ProjectiveZeroFiber.zeroFibreIso_inv_specialization, zeroMark_fst]

@[reassoc] theorem conicMark_ground (i : Fin 4) : conicMark K i ≫
    ProjectiveNode.structureMorphism K = 𝟙 _ := by
  rw [conicMark, Category.assoc, ProjectiveZeroFiber.zeroFibreIso_inv_structure, zeroMark_snd]

theorem infinity_evaluations :
    (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom.comp
      (ProjectiveInfinityZero.evaluation K) =
    (NodeAlgebra.atOrigin K).toRingHom.comp
      (Polynomial.aeval (0 : Polynomial K) : Polynomial (Polynomial K) →ₐ[Polynomial K]
        Polynomial K).toRingHom := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro p
    simp [ProjectiveInfinityZero.evaluation]
  · simp [ProjectiveInfinityZero.evaluation]

@[reassoc] theorem infinityPoint_specialization (b : Bool) :
    (infinityPoint K ≫ componentMorphism K b) ≫ ProjectiveZeroFiber.specializationMorphism K =
      ProjectiveZeroFiber.zeroPoint K ≫ infinitySection K b := by
  rw [ProjectiveComponentSpecialPoints.infinityPoint_component, Category.assoc,
    ProjectiveZeroFiber.specialization_on_infinityChart, infinitySection]
  rw [ProjectiveInfinityZero.evaluationMorphism, ← Category.assoc, ProjectiveZeroFiber.zeroPoint, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  exact congrArg CommRingCat.ofHom (infinity_evaluations K)

@[reassoc] theorem infinityPoint_ground (b : Bool) :
    (infinityPoint K ≫ componentMorphism K b) ≫ ProjectiveNode.structureMorphism K = 𝟙 _ := by
  rw [ProjectiveComponentSpecialPoints.infinityPoint_component, Category.assoc,
    ProjectiveZeroFiber.specialInfinityEmbedding_base]
  exact ProjectiveScalarFibre.scalarPoint_ground K 0

def branchOneEvaluation (b : Bool) : K[X][Y] →ₐ[K] K :=
  ((Polynomial.aeval (1 : K)).comp (selectedBranch K b)).comp
    (Ideal.Quotient.mkₐ K (NodeAlgebra.nodeIdeal K))

theorem branchOne_evaluations (b : Bool) : branchOneEvaluation K b =
    (NodeAlgebra.atOrigin K).comp (movingPlaneMap K (!b)) := by
  apply AlgHom.coe_ringHom_injective
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      change branchOneEvaluation K b (algebraMap K K[X][Y] a) =
        ((NodeAlgebra.atOrigin K).comp (movingPlaneMap K (!b))) (algebraMap K K[X][Y] a)
      rw [AlgHom.commutes, AlgHom.commutes]
    · change (Polynomial.aeval (1 : K)) (selectedBranch K b (NodeAlgebra.xClass K)) =
        NodeAlgebra.atOrigin K (movingPlaneMap K (!b) (NodeAlgebra.innerX K))
      rw [movingPlaneMap_x]
      cases b <;> simp [selectedBranch, NodeAlgebra.atOrigin]
  · change (Polynomial.aeval (1 : K)) (selectedBranch K b (NodeAlgebra.yClass K)) =
      NodeAlgebra.atOrigin K (movingPlaneMap K (!b) (NodeAlgebra.outerY K))
    rw [movingPlaneMap_y]
    cases b <;> simp [selectedBranch, NodeAlgebra.atOrigin]

@[reassoc] theorem affineOne_specialization (b : Bool) :
    (affinePoint K 1 ≫ componentMorphism K b) ≫ ProjectiveZeroFiber.specializationMorphism K =
      ProjectiveZeroFiber.zeroPoint K ≫ movingSection K (!b) := by
  simp only [affinePoint, Category.assoc]
  rw [reassoc_of% (componentMorphism_affineBranch K b),
    ProjectiveZeroFiber.specialization_on_nodeChart]
  change _ = ProjectiveZeroFiber.zeroPoint K ≫
    (Spec.map (CommRingCat.ofHom (movingPlaneMap K (!b)).toRingHom) ≫
      ProjectiveZeroFiber.familyZEmbedding K)
  simp only [ProjectiveZeroFiber.zeroPoint, ProjectiveZeroFiber.nodeQuotientMorphism,
    ← Category.assoc, ← Spec.map_comp]
  congr 2
  exact congrArg CommRingCat.ofHom (congrArg AlgHom.toRingHom (branchOne_evaluations K b))

@[reassoc] theorem affineOne_ground (b : Bool) :
    (affinePoint K 1 ≫ componentMorphism K b) ≫ ProjectiveNode.structureMorphism K = 𝟙 _ := by
  simp only [affinePoint, Category.assoc]
  rw [reassoc_of% (componentMorphism_affineBranch K b),
    ProjectiveNode.nodeChartEmbedding_base]
  simp only [← Spec.map_comp]
  rw [← Spec.map_id (CommRingCat.of K)]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact ((Polynomial.aeval (1 : K)).comp (selectedBranch K b)).commutes a

private theorem conicMark_eq (i : Fin 4) (r : Spec (CommRingCat.of K) ⟶ ProjectiveNode.conic K)
    (ht : r ≫ ProjectiveZeroFiber.specializationMorphism K =
      ProjectiveZeroFiber.zeroPoint K ≫ fourSections K i)
    (hk : r ≫ ProjectiveNode.structureMorphism K = 𝟙 _) : conicMark K i = r := by
  apply (cancel_mono (ProjectiveZeroFiber.zeroFibreIso K).hom).mp
  rw [conicMark, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply pullback.hom_ext
  · rw [zeroMark_fst, Category.assoc, ProjectiveZeroFiber.zeroFibreIso_hom_fst]
    exact ht.symm
  · rw [zeroMark_snd, Category.assoc, ProjectiveZeroFiber.zeroFibreIso_hom_snd]
    exact hk.symm

theorem conicMark_infinity (b : Bool) : conicMark K (infinityLabel b) =
    infinityPoint K ≫ componentMorphism K b := by
  apply conicMark_eq
  · cases b
    · exact infinityPoint_specialization K false
    · exact infinityPoint_specialization K true
  · exact infinityPoint_ground K b

theorem conicMark_moving (b : Bool) : conicMark K (movingLabel b) =
    affinePoint K 1 ≫ componentMorphism K b := by
  apply conicMark_eq
  · cases b
    · exact affineOne_specialization K false
    · exact affineOne_specialization K true
  · exact affineOne_ground K b


theorem zeroPoint_preimage_openBase : ProjectiveZeroFiber.zeroPoint K ⁻¹ᵁ
    ProjectiveMarkedSmoothing.baseOpen K = ⊤ := by
  change Spec.map (CommRingCat.ofHom (NodeAlgebra.atOrigin K).toRingHom) ⁻¹ᵁ
    PrimeSpectrum.basicOpen (X - 1 : Polynomial K) = _
  erw [SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (NodeAlgebra.atOrigin K (X - 1)) = ⊤
  have he : NodeAlgebra.atOrigin K (X - 1) = (-1 : K) := by simp [NodeAlgebra.atOrigin]
  rw [he]
  apply top_unique
  intro p hp
  change (-1 : K) ∉ p.asIdeal
  intro h
  apply p.isPrime.one_notMem
  simpa using p.asIdeal.neg_mem h

scoped instance openBaseEmbedding_open : IsOpenImmersion (ProjectiveMarkedSmoothing.baseEmbedding K) := by
  change IsOpenImmersion (ProjectiveMarkedSmoothing.baseOpen K).ι
  infer_instance
open scoped WP.Geometry.ProjectiveZeroMarkedPoints

def zeroOpenBase : Spec (CommRingCat.of K) ⟶ ProjectiveMarkedSmoothing.OpenBase K :=
  IsOpenImmersion.lift (ProjectiveMarkedSmoothing.baseEmbedding K)
    (ProjectiveZeroFiber.zeroPoint K) (by
      rintro z ⟨x, rfl⟩
      change ProjectiveZeroFiber.zeroPoint K x ∈
        (ProjectiveMarkedSmoothing.baseEmbedding K).opensRange
      change ProjectiveZeroFiber.zeroPoint K x ∈ (ProjectiveMarkedSmoothing.baseOpen K).ι.opensRange
      rw [Scheme.Opens.opensRange_ι]
      change x ∈ ProjectiveZeroFiber.zeroPoint K ⁻¹ᵁ ProjectiveMarkedSmoothing.baseOpen K
      rw [zeroPoint_preimage_openBase]
      trivial)

@[reassoc] theorem zeroOpenBase_embedding : zeroOpenBase K ≫
    ProjectiveMarkedSmoothing.baseEmbedding K = ProjectiveZeroFiber.zeroPoint K :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc] theorem restrictedMark_atZero_total (i : Fin 4) : zeroOpenBase K ≫
    ProjectiveMarkedSmoothing.mark K i ≫ ProjectiveMarkedSmoothing.toTotal K =
      ProjectiveZeroFiber.zeroPoint K ≫ fourSections K i := by
  rw [ProjectiveMarkedSmoothing.mark_fst, ← Category.assoc, zeroOpenBase_embedding]

@[reassoc] theorem restrictedMark_atZero_base (i : Fin 4) : zeroOpenBase K ≫
    ProjectiveMarkedSmoothing.mark K i ≫ ProjectiveMarkedSmoothing.structureMorphism K = zeroOpenBase K := by
  rw [ProjectiveMarkedSmoothing.mark_snd, Category.comp_id]

def restrictedZeroMark (i : Fin 4) : Spec (CommRingCat.of K) ⟶ ProjectiveZeroFiber.ZeroFiber K :=
  pullback.lift (zeroOpenBase K ≫ ProjectiveMarkedSmoothing.mark K i ≫
    ProjectiveMarkedSmoothing.toTotal K) (𝟙 _) (by
      simp only [Category.assoc]
      rw [restrictedMark_atZero_total_assoc, fourSections_base,
        Category.comp_id, Category.id_comp])

theorem restrictedZeroMark_eq (i : Fin 4) : restrictedZeroMark K i = zeroMark K i := by
  apply pullback.hom_ext
  · rw [restrictedZeroMark, pullback.lift_fst, zeroMark_fst, restrictedMark_atZero_total]
  · rw [restrictedZeroMark, pullback.lift_snd, zeroMark_snd]

@[reassoc] theorem restrictedZeroMark_conic (i : Fin 4) : restrictedZeroMark K i ≫
    (ProjectiveZeroFiber.zeroFibreIso K).inv = conicMark K i := by
  rw [restrictedZeroMark_eq]
  rfl

end WP.Geometry.ProjectiveZeroMarkedPoints
