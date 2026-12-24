import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeTVApplication.ChildTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGeometry.Incidence

/-! The size in the ordinary-child leaf mass counts the actual red leaves
remaining in the native graft after removing its artificial incoming leaf. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.NativeTVApplication

open WP.V5.Brownian.BC.Geometry VertexRoot CyclicReroot FiniteForestGeometry FiniteAnySidePriorProposal

abbrev ActualNonrootRedLeaf (t : FiniteTree) :=
  {v : RealChildVertex (.inl t) // IsLeaf (.inl t) v.val}

private def actualNonrootRedLeaf (t : FiniteTree) (i : LeafNodeIndex t.1) :
    ActualNonrootRedLeaf t :=
  ⟨⟨actualLeafVertex t (.inr i), by
    unfold actualLeafVertex
    rw [vertexPartition_leaf]
    exact Option.some_ne_none _⟩, actual_vertexAngles_leaf t (.inr i)⟩

/-- The original leaf index counts the actual red leaf vertices of a grafted
ordinary child, with its artificial entry vertex removed. -/
theorem actual_nonroot_red_leaf_count (t : FiniteTree) :
    Nat.card (ActualNonrootRedLeaf t) = t.1.numLeaves := by
  have hInj : Function.Injective (actualNonrootRedLeaf t) := by
    intro i j h
    have he := congrArg (fun v : ActualNonrootRedLeaf t => v.val.val) h
    exact Sum.inr.inj (Sum.inr.inj ((vertexPartitionEquiv t.1).injective
      ((vertexIndexEquiv t).injective he)))
  have hSurj : Function.Surjective (actualNonrootRedLeaf t) := by
    intro v
    obtain ⟨i, hi⟩ := finite_leaf_index t v.val.val v.property
    rw [← vertexPartition_leaf] at hi
    rcases i with i | i
    · have hNone : v.val.val.val = none := (congrArg Subtype.val hi).symm
      exact (v.val.property hNone).elim
    · exact ⟨i, Subtype.ext (Subtype.ext hi)⟩
  rw [← Nat.card_congr (Equiv.ofBijective (actualNonrootRedLeaf t) ⟨hInj, hSurj⟩), leafNodeIndex_card]

/-- The original total leaf count is the cardinality of the actual full
finite graft's red leaf vertices. The root contributes ε and each child
contributes precisely its remaining nonroot red vertices. -/
theorem actual_grafted_red_leaf_count (d : FiniteForestSeed) :
    Nat.card {v : GraftVertex (finiteGraftedData d) // forestLeaf d v} = forestLeafCount d := by
  let patch : FiniteTree := ⟨d.1.shape, d.2.1.1⟩
  have redLeaf (i : RedPiece d.1) : forestLeaf d (.inl (.inr i)) := by
    change IsLeaf (.inl patch) (actualLeafVertex patch (redPieceLeaf d.1 i))
    exact actual_vertexAngles_leaf patch _
  have cubicNotLeaf (i : CubicIndex d.1.shape) : ¬ forestLeaf d (.inl (.inl i)) := by
    change ¬ IsLeaf (.inl patch) (actualCubicVertex patch i)
    intro h
    change vertexAngles (.inl patch) (actualCubicVertex patch i) = none at h
    unfold actualCubicVertex at h
    rw [actual_vertexAngles_cubic] at h
    contradiction
  let atRoot : RedPiece d.1 ≃ {v : InteriorIndex d.1 // forestLeaf d (.inl v)} :=
    Equiv.ofBijective (fun i => ⟨.inr i, redLeaf i⟩) (by
      constructor
      · intro i j h
        exact Sum.inr.inj (congrArg Subtype.val h)
      · rintro ⟨i | i, h⟩
        · exact (cubicNotLeaf i h).elim
        · exact ⟨i, rfl⟩)
  let atChildren : {v : Σ j : BlackPort d.1, RealChildVertex (.inl (d.2.2 j)) //
      forestLeaf d (.inr v)} ≃ Σ j : BlackPort d.1, ActualNonrootRedLeaf (d.2.2 j) :=
    { toFun v := ⟨v.val.1, ⟨v.val.2, v.property⟩⟩
      invFun v := ⟨⟨v.1, v.2.val⟩, v.2.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let childFinite (j : BlackPort d.1) : Finite (ActualNonrootRedLeaf (d.2.2 j)) := by
    let vertices := actualFiniteVertex_fintype (d.2.2 j)
    exact Finite.of_injective (fun v => v.val.val) (fun _ _ h => Subtype.ext (Subtype.ext h))
  let rootFinite : Finite {v : InteriorIndex d.1 // forestLeaf d (.inl v)} :=
    Finite.of_equiv _ atRoot
  let allChildrenFinite : Finite {v : Σ j : BlackPort d.1, RealChildVertex (.inl (d.2.2 j)) //
      forestLeaf d (.inr v)} := Finite.of_equiv _ atChildren.symm
  calc
    _ = Nat.card {v : InteriorIndex d.1 // forestLeaf d (.inl v)} +
        Nat.card {v : Σ j : BlackPort d.1, RealChildVertex (.inl (d.2.2 j)) // forestLeaf d (.inr v)} :=
      (Nat.card_congr (Equiv.subtypeSum (p := forestLeaf d))).trans
        (@Nat.card_sum _ _ rootFinite allChildrenFinite)
    _ = Nat.card (RedPiece d.1) + Nat.card (Σ j : BlackPort d.1, ActualNonrootRedLeaf (d.2.2 j)) :=
      congrArg₂ (· + ·) (Nat.card_congr atRoot).symm (Nat.card_congr atChildren)
    _ = _ := by simp only [redPiece_card, Nat.card_sigma, actual_nonroot_red_leaf_count, forestLeafCount]

/-- `f_m` in the root decoration and likelihood results uses precisely the
actual red-nonroot leaf count on the same original ordinary tree. -/
theorem ordinaryLeafMass_eq_actual_nonroot_red_leaf_count (m : ℕ) :
    ordinaryLeafMass m = ordinaryChildLaw {t | Nat.card (ActualNonrootRedLeaf t) = m} := by
  simp only [ordinaryLeafMass, actual_nonroot_red_leaf_count]

/-- The original `f_m ~ c m⁻³ᐟ²` for the actual red vertices of the ordinary
child retained by the graft. -/
theorem actual_nonroot_red_leaf_mass_asymptotic :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun m : ℕ =>
      (ordinaryChildLaw {t | Nat.card (ActualNonrootRedLeaf t) = m}).toReal /
        (m : ℝ) ^ (-((3 : ℝ) / 2))) atTop (𝓝 c) := by
  refine ⟨childTailConstant, childTailConstant_pos, ?_⟩
  simpa only [← ordinaryLeafMass_eq_actual_nonroot_red_leaf_count] using ordinaryLeafMass_regularVariation

/-- The matching uniform point-mass estimate in the same retained red-leaf
coordinate. The threshold is exactly the positive nonroot count. -/
theorem actual_nonroot_red_leaf_mass_uniform_power_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      ordinaryChildLaw {t | Nat.card (ActualNonrootRedLeaf t) = m} ≤
        ENNReal.ofReal (C * (m : ℝ) ^ (-((3 : ℝ) / 2))) := by
  simpa only [← ordinaryLeafMass_eq_actual_nonroot_red_leaf_count] using ordinaryLeafMass_uniform_power_bound

end WP.V5.Brownian.BC.NativeTVApplication
