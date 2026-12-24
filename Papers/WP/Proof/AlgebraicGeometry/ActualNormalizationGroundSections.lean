import Papers.WP.Proof.AlgebraicGeometry.ActualProperConnectedGroundConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedCurveComponentNormalizationCoproduct
import Papers.WP.Proof.AlgebraicGeometry.ActualSchemeCofanGlobalSections

/-! Ground sections of the actual disjoint union of normalized components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry

namespace WP.AlgebraicGeometry.MarkedCurves

section Coproduct

variable {K : Type} [Field K] {ι : Type} (N : ι → Scheme.{0})
  (q : (∐ N) ⟶ Spec (CommRingCat.of K))

private abbrev componentGround (i : ι) := Sigma.ι N i ≫ q

private def componentConstants
    (h : ∀ i, Function.Bijective (GroundSections.constants (componentGround N q i)))
    (i : ι) : K ≃+* Γ(N i, ⊤) :=
  RingEquiv.ofBijective (GroundSections.constants (componentGround N q i)).hom (h i)

/-- The genuine ground sections of a coproduct whose components have
only constant functions read as one field value on each actual component. -/
def actualCoproductGroundSectionsEquiv
    (h : ∀ i, Function.Bijective (GroundSections.constants (componentGround N q i))) :
    (affineGroundStructureModuleSheaf q).obj.obj (op ⊤) ≃ₗ[K] (ι → K) := by
  let restrict := actualSchemeCofanGlobalSectionsEquiv (Sigma.ι N) (coproductIsCoproduct N)
  let F := restrict.trans (RingEquiv.piCongrRight fun i => (componentConstants N q h i).symm)
  refine { __ := F.toAddEquiv, map_smul' := ?_ }
  intro b s
  funext i
  let s₀ : Γ(∐ N, ⊤) := s
  let f := (initialOpOfTerminal isTerminalTop).to (op (⊤ : (∐ N).Opens))
  change F ((∐ N).presheaf.map f (GroundSections.constants q b) * s₀) i = b * F s₀ i
  have hf : f = 𝟙 (op (⊤ : (∐ N).Opens)) := Subsingleton.elim _ _
  rw [hf, (∐ N).presheaf.map_id, map_mul]
  change (componentConstants N q h i).symm
    ((Sigma.ι N i).appTop (GroundSections.constants q b)) * F s₀ i = _
  change (componentConstants N q h i).symm
    ((GroundSections.constants q ≫ (Sigma.ι N i).appTop) b) * F s₀ i = _
  rw [GroundSections.constants_naturality]
  exact congrArg (· * F s₀ i) ((componentConstants N q h i).symm_apply_apply b)

end Coproduct

set_option maxHeartbeats 1800000 in
-- Transporting the componentwise constants requires the actual normalization coprojections.
/-- The actual normalized components of a proper reduced curve have one
independent ground constant for each original irreducible component. -/
def actualNormalizationGroundSectionsEquiv
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] {n : ℕ}
    (e : Fin (n + 1) ≃ IrreducibleComponent X) :
    (affineGroundStructureModuleSheaf (actualReducedCurveComponentNormalizationMap e ≫ q)).obj.obj
      (op ⊤) ≃ₗ[K] (Fin (n + 1) → K) := by
  let N := fun j => actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
  let p := actualReducedCurveComponentNormalizationMap e ≫ q
  have h (j : Fin (n + 1)) : Function.Bijective (GroundSections.constants (Sigma.ι N j ≫ p)) := by
    let Z := actualReducedCurveComponent (e j)
    let i := actualReducedCurveComponentι (e j)
    let ν := actualIntegralSchemeNormalizationMap Z
    have hp : Sigma.ι N j ≫ p = ν ≫ i ≫ q := by
      change Sigma.ι N j ≫ (Sigma.desc _ ≫ q) = _
      rw [← Category.assoc, Sigma.ι_comp_desc, Category.assoc]
    rw [hp]
    let : IsFinite ν := actualIntegralSchemeNormalizationMap_finite (i ≫ q)
    let : IsProper (ν ≫ i ≫ q) := inferInstance
    exact actualProperConnectedReduced_groundConstants_bijective _
  exact actualCoproductGroundSectionsEquiv N p h

/-- The dimension of the ground sections counts the actual normalized components. -/
theorem actualNormalizationGroundSections_finrank
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] {n : ℕ}
    (e : Fin (n + 1) ≃ IrreducibleComponent X) :
    Module.finrank K ((affineGroundStructureModuleSheaf
      (actualReducedCurveComponentNormalizationMap e ≫ q)).obj.obj (op ⊤)) = n + 1 := by
  rw [(actualNormalizationGroundSectionsEquiv q e).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end WP.AlgebraicGeometry.MarkedCurves
