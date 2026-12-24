import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeNeighbourhoodCompletion
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodalChartResidueFiniteSeparable
import Mathlib.RingTheory.LocalRing.Module

/-! The real completed binary node supplies two original stalk parameters,
with the same first-order coordinates under completion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing AdicCompletion
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

private abbrev RC := AdicCompletion (maximalIdeal R) R

set_option maxHeartbeats 1400000 in
-- Descend the two actual coordinates using reduction, then apply Nakayama to the original ideal.
/-- A generating pair of the genuinely completed maximal ideal lifts to
an original generating pair with exactly the same first-order reductions. -/
theorem actualLocalParameters_liftCompletedPair (u v : RC (R := R))
    (hUV : maximalIdeal (RC (R := R)) = Ideal.span {u, v}) :
    ∃ a b : R, maximalIdeal R = Ideal.span {a, b} ∧
      Ideal.Quotient.mk (maximalIdeal R ^ 2) a = AdicCompletion.evalₐ (maximalIdeal R) 2 u ∧
      Ideal.Quotient.mk (maximalIdeal R ^ 2) b = AdicCompletion.evalₐ (maximalIdeal R) 2 v := by
  let S := R ⧸ maximalIdeal R ^ 2
  let : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (Ideal.pow_le_self (by decide)))
  let p : R →+* S := Ideal.Quotient.mk _
  have hp : Function.Surjective p := Ideal.Quotient.mk_surjective
  let : IsLocalRing S := IsLocalRing.of_surjective' p hp
  let g : RC (R := R) →+* S := (AdicCompletion.evalₐ (maximalIdeal R) 2).toRingHom
  have hg : Function.Surjective g := AdicCompletion.surjective_evalₐ (maximalIdeal R) 2
  obtain ⟨a, ha⟩ := hp (g u)
  obtain ⟨b, hb⟩ := hp (g v)
  refine ⟨a, b, ?_, ha, hb⟩
  let I : Ideal R := Ideal.span {a, b}
  have hI : I.map p = maximalIdeal S := by
    change (Ideal.span {a,b}).map p = _
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, ha, hb,
      ← Set.image_singleton, ← Set.image_insert_eq, ← Ideal.map_span, ← hUV,
      map_maximalIdeal_of_surjective _ hg]
  have hmp : (maximalIdeal R).map p = maximalIdeal S := map_maximalIdeal_of_surjective p hp
  apply le_antisymm
  · apply Submodule.le_of_le_smul_of_le_jacobson_bot
      (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson ⊥)
    rw [smul_eq_mul, ← pow_two, ← Ideal.mk_ker (I := maximalIdeal R ^ 2), RingHom.ker_eq_comap_bot]
    change maximalIdeal R ≤ I ⊔ (⊥ : Ideal S).comap p
    rw [← Ideal.comap_map_of_surjective p hp, ← Ideal.map_le_iff_le_comap, hI, hmp]
  · have hLocal : IsLocalHom p := IsLocalHom.of_surjective p hp
    rw [← maximalIdeal_comap p, ← Ideal.map_le_iff_le_comap, hI]

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}

omit [IsAlgClosed K] in
private theorem residueMap_surjective_of_ground {Y Z : Scheme.{0}} (f : Y ⟶ Z)
    (p : Z ⟶ Spec (CommRingCat.of K)) (y : Y)
    (h : Function.Surjective ((residue (Y.presheaf.stalk y)).comp
      (groundStalkScalar (f ≫ p) y))) :
    Function.Surjective (ResidueField.map (f.stalkMap y).hom) := by
  intro r
  obtain ⟨k, hk⟩ := h r
  refine ⟨residue (Z.presheaf.stalk (f y)) (groundStalkScalar p (f y) k), ?_⟩
  rw [ResidueField.map_residue]
  change residue (Y.presheaf.stalk y)
    (((f.stalkMap y).hom.comp (groundStalkScalar p (f y))) k) = r
  rw [groundStalkScalar_natural]
  exact hk

private theorem splitNodeFormal_maximalIdeal_span (K : Type) [Field K] :
    let P := MvPowerSeries (Fin 2) K
    let J : Ideal P := Ideal.span {MvPowerSeries.X 0 * MvPowerSeries.X 1}
    maximalIdeal (SplitNodeFormalRing K) =
      Ideal.span {Ideal.Quotient.mk J (MvPowerSeries.X 0),
        Ideal.Quotient.mk J (MvPowerSeries.X 1)} := by
  let P := MvPowerSeries (Fin 2) K
  let j : P →+* SplitNodeFormalRing K := Ideal.Quotient.mk _
  have hj : Function.Surjective j := Ideal.Quotient.mk_surjective
  have hPair : Set.range (MvPowerSeries.X : Fin 2 → P) =
      {MvPowerSeries.X 0, MvPowerSeries.X 1} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  change maximalIdeal (SplitNodeFormalRing K) =
    Ideal.span {j (MvPowerSeries.X 0), j (MvPowerSeries.X 1)}
  rw [← map_maximalIdeal_of_surjective _ hj, binaryPowerSeries_maximalIdeal_eq_span, hPair,
    Ideal.map_span, Set.image_insert_eq, Set.image_singleton]

set_option maxHeartbeats 1400000 in
-- The two étale residue maps are surjective over the original algebraically closed field.
/-- The original stalk of a genuine nodal point has two actual parameters.
They lift the two coordinates of the original completed binary node. -/
theorem actualNodeNeighbourhood_stalkParameters {x : X} (c : NodeNeighbourhood q x)
    [LocallyOfFiniteType q] :
    ∃ u v : X.presheaf.stalk x, maximalIdeal (X.presheaf.stalk x) = Ideal.span {u, v} := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let L := c.U.residueField c.point
  let : Algebra K L := (nodeChartResidueGround c).toAlgebra
  have hData := nodeChartResidueGround_finiteSeparable c
  let : Module.Finite K L := hData.1
  have hG : Function.Surjective (nodeChartResidueGround c) :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := L)).2
  rw [nodeChartResidueGround_eq_residue] at hG
  have hCurve := residueMap_surjective_of_ground c.toCurve q c.point hG
  have hNode := residueMap_surjective_of_ground c.toNode (nodeGround K) c.point (by
    rw [← c.ground_square]
    exact hG)
  let : Algebra K (RC (R := X.presheaf.stalk x)) := (groundCompletedStalkScalar q x).toAlgebra
  obtain ⟨E⟩ := nodeNeighbourhood_completedStalkModel c hCurve hNode
  let P := MvPowerSeries (Fin 2) K
  let j : P →+* SplitNodeFormalRing K := Ideal.Quotient.mk _
  have hPair : maximalIdeal (RC (R := X.presheaf.stalk x)) =
      Ideal.span {E (j (MvPowerSeries.X 0)), E (j (MvPowerSeries.X 1))} := by
    rw [← map_ringEquiv_maximalIdeal E.toRingEquiv, splitNodeFormal_maximalIdeal_span,
      Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    rfl
  obtain ⟨u, v, huv, -, -⟩ := actualLocalParameters_liftCompletedPair _ _ hPair
  exact ⟨u, v, huv⟩

end WP.AlgebraicGeometry
