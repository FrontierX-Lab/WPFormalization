import Papers.WP.Proof.Local.PrimitiveWindowDefinitions
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Compactness.Lindelof

/-! The actual effective PSL₂ action and its elementary topological structure.
This module supplies no WP law, local limit, carrier identity, or random-group
invariance assumption. -/

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set Topology
namespace WP.V5.Local.Representation
open WP.V5.Local

/-- The action is the actual PGL-induced action, with no choice of SL₂ lift. -/
instance psl2MulAction : MulAction PSL2 ℍ :=
  MulAction.compHom ℍ Matrix.ProjectiveSpecialLinearGroup.toPGL

@[simp] theorem smul_eq_act (a : PSL2) (z : ℍ) : a • z = act a z := rfl

@[simp] theorem mk_smul (a : SL(2, ℝ)) (z : ℍ) :
    (QuotientGroup.mk a : PSL2) • z = a • z := rfl

instance psl2Isometric : IsIsometricSMul PSL2 ℍ := by
  constructor
  intro a
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  simpa only [mk_smul] using isometry_smul ℍ a

instance sl2SecondCountable : SecondCountableTopology SL(2, ℝ) := by
  let : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.isInducing.secondCountableTopology

instance sl2LocallyCompact : LocallyCompactSpace SL(2, ℝ) := by
  let : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

instance psl2SecondCountable : SecondCountableTopology PSL2 :=
  (QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center SL(2, ℝ))).secondCountableTopology

instance psl2LocallyCompact : LocallyCompactSpace PSL2 :=
  (QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center SL(2, ℝ))).locallyCompactSpace

/-- Joint continuity descends from the actual SL₂ action through its quotient map. -/
instance psl2ContinuousSMul : ContinuousSMul PSL2 ℍ where
  continuous_smul := by
    let q : SL(2, ℝ) × ℍ → PSL2 × ℍ := Prod.map QuotientGroup.mk id
    have hq : IsOpenQuotientMap q :=
      QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id
    apply hq.continuous_comp_iff.mp
    change Continuous (fun p : SL(2, ℝ) × ℍ => p.1 • p.2)
    exact continuous_smul

/-- A discrete subgroup of this actual second-countable group is countable. -/
instance countable_discrete_subgroup (Γ : Subgroup PSL2) [DiscreteTopology Γ] : Countable Γ :=
  countable_of_Lindelof_of_discrete

end WP.V5.Local.Representation
