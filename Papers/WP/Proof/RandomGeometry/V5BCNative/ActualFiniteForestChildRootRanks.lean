import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestPhysicalLeafSlots
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideChartPoints
import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeTVApplication.ActualChildLeafCount
import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedChildJoint.PortEvents

/-! The original uniform physical leaf root visits an actual retained
child with exactly its share of red nonroot leaves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot FiniteAnySidePriorProposal FiniteAnySideBaseProposal
open SelectedChildJoint StarFactor
open NativeTVApplication WP.V5.Brownian.BC.Geometry

private def physicalLeafInActualChild (d : FiniteForestSeed) (p : BlackPort d.1)
    (v : ActualNonrootRedLeaf (d.2.2 p)) :
    {z : ForestPhysicalLeaf d // forestPhysicalLeafSlot d z = p.val} :=
  ⟨⟨.inr ⟨p,v.val⟩,v.property⟩,rfl⟩

private theorem physicalLeafInActualChild_bijective (d : FiniteForestSeed) (p : BlackPort d.1) :
    Function.Bijective (physicalLeafInActualChild d p) := by
  refine ⟨?_,?_⟩
  · intro a b h
    have he : (⟨p,a.val⟩ : Σ q : BlackPort d.1,
        RealChildVertex ((finiteGraftedData d).children q)) = ⟨p,b.val⟩ :=
      Sum.inr.inj (congrArg (fun z => z.val.val) h)
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  · rintro ⟨⟨v,hV⟩,hSlot⟩
    rcases v with (c | r) | ⟨j,v⟩
    · let t : FiniteTree := ⟨d.1.shape,d.2.1.1⟩
      change vertexAngles (.inl t) (vertexIndexEquiv t (vertexPartitionEquiv t.1 (.inl c))) =
        none at hV
      rw [actual_vertexAngles_cubic] at hV
      cases hV
    · have he : redPieceLeaf d.1 r = p.val := hSlot
      exact (p.property ((actualRedPiece_slot d.1 r).trans (congrArg some he))).elim
    · have he : j = p := Subtype.ext hSlot
      subst j
      exact ⟨⟨v,hV⟩,rfl⟩

/-- The actual nonroot red leaves of the selected child, identified with
exactly their original global physical root ranks. -/
def forestChildPhysicalRankEquiv (d : FiniteForestSeed) (p : BlackPort d.1) :
    ActualNonrootRedLeaf (d.2.2 p) ≃
      {k : Fin ((fullForestTree d).1.numLeaves + 1) //
        forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d k) = p.val} :=
  (Equiv.ofBijective _ (physicalLeafInActualChild_bijective d p)).trans
    (((forestPhysicalLeafEquiv d).subtypeEquiv (fun _ => Iff.rfl)).symm)

/-- The rank equivalence retains the same actual child vertex in the
original finite forest, including its actual angular coordinates. -/
theorem forestChildPhysicalRankEquiv_vertex (d : FiniteForestSeed) (p : BlackPort d.1)
    (v : ActualNonrootRedLeaf (d.2.2 p)) :
    (forestPhysicalLeafAtRank d (forestChildPhysicalRankEquiv d p v).val).val =
      .inr ⟨p, v.val⟩ := by
  let e := (forestPhysicalLeafEquiv d).subtypeEquiv
    (p := fun k => forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d k) = p.val)
    (q := fun u => forestPhysicalLeafSlot d u = p.val) (fun _ => Iff.rfl)
  have h := e.apply_symm_apply (physicalLeafInActualChild d p v)
  exact congrArg (fun y => y.val.val) h

/-- The original uniform global root charges every set of original leaves
of a fixed retained child in proportion to its exact cardinality. -/
theorem actual_uniform_forest_root_child_subset (N : ℕ) (d : FiniteForestSeed)
    (hN : forestLeafCount d = N + 1) (p : BlackPort d.1)
    (A : Set (ActualNonrootRedLeaf (d.2.2 p))) :
    let e : Fin (N + 1) ≃ Fin ((fullForestTree d).1.numLeaves + 1) :=
      finCongr (hN.symm.trans (forestLeafCount_eq_fullForestTree_size d))
    let f := fun v : ActualNonrootRedLeaf (d.2.2 p) =>
      e.symm (forestChildPhysicalRankEquiv d p v).val
    uniformForestCycle N (f '' A) = ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * A.encard.toENNReal := by
  intro e f
  have hInjective : Function.Injective f := by
    intro u v h
    exact (forestChildPhysicalRankEquiv d p).injective (Subtype.ext (e.symm.injective h))
  rw [uniformForestCycle, Measure.smul_apply, smul_eq_mul,
    Measure.count_apply (f '' A).toFinite.measurableSet, hInjective.encard_image A]
  push_cast
  rfl

/-- The selected finite child's rank fiber has exactly the actual red
nonroot leaf count. The artificial incoming leaf is excluded. -/
theorem actual_forest_child_leaf_rank_card (d : FiniteForestSeed) (p : BlackPort d.1) :
    Nat.card {k : Fin ((fullForestTree d).1.numLeaves + 1) //
      forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d k) = p.val} =
      (d.2.2 p).1.numLeaves := by
  let e := forestPhysicalLeafEquiv d
  let f : {k : Fin ((fullForestTree d).1.numLeaves + 1) //
      forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d k) = p.val} ≃
      {z : ForestPhysicalLeaf d // forestPhysicalLeafSlot d z = p.val} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  let g := Equiv.ofBijective _ (physicalLeafInActualChild_bijective d p)
  exact (Nat.card_congr (f.trans g.symm)).trans (actual_nonroot_red_leaf_count _)

/-- Under the existing original uniform-root law, a given actual child
has its exact size fraction, on the same physical finite forest. -/
theorem actual_uniform_forest_root_child_mass (N : ℕ) (d : FiniteForestSeed)
    (hN : forestLeafCount d = N + 1) (p : BlackPort d.1) :
    let e : Fin (N + 1) ≃ Fin ((fullForestTree d).1.numLeaves + 1) :=
      finCongr (hN.symm.trans (forestLeafCount_eq_fullForestTree_size d))
    uniformForestCycle N {k | forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d (e k)) = p.val} =
      ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((d.2.2 p).1.numLeaves : ℝ≥0∞) := by
  intro e
  let S : Set (Fin (N+1)) :=
    {k | forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d (e k)) = p.val}
  have hS : MeasurableSet S := S.toFinite.measurableSet
  let f : S ≃ {k : Fin ((fullForestTree d).1.numLeaves + 1) //
      forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d k) = p.val} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  have hCard : Nat.card S = (d.2.2 p).1.numLeaves :=
    (Nat.card_congr f).trans (actual_forest_child_leaf_rank_card d p)
  change uniformForestCycle N S = _
  rw [uniformForestCycle,Measure.smul_apply,smul_eq_mul,Measure.count_apply hS,
    show S.encard = (Nat.card S : ℕ∞) from ENat.card_eq_coe_natCard ↥S,
    ENat.toENNReal_coe,hCard]
  push_cast
  rfl

/-- For the genuine recorded large child, the uniform physical root lies
outside it with exactly the complete side mass's leaf fraction. -/
theorem actual_uniform_forest_root_recorded_child_probability (N : ℕ) (d : FiniteForestSeed)
    (hN : forestLeafCount d = N + 1) (C : CompleteDecoration) (t : FiniteTree)
    (hT : jointCode (N + 1) d = Sum.inr (C, t)) :
    let e : Fin (N + 1) ≃ Fin ((fullForestTree d).1.numLeaves + 1) :=
      finCongr (hN.symm.trans (forestLeafCount_eq_fullForestTree_size d))
    ∃ p : BlackPort d.1, d.2.2 p = t ∧
      (uniformForestCycle N).real
        {k | forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d (e k)) = p.val} =
      1 - (completeSideMass C : ℝ) / (N + 1) := by
  intro e
  have hMem : jointCode (N + 1) d ∈ (Sum.inr : _ → JointCemetery) '' {(C,t)} := by
    rw [hT]
    exact ⟨(C,t),by simp,rfl⟩
  obtain ⟨p,hBig,hPair⟩ := (jointCode_live_iff (N + 1) d hN {(C,t)}).mp hMem
  have hChild : d.2.2 p = t := congrArg Prod.snd (Set.mem_singleton_iff.mp hPair)
  have hSize := (actual_recorded_child_size (N + 1) d hN C t hT).1
  have hSide : completeSideMass C ≤ N + 1 := by
    have hp := t.1.numLeaves_pos
    omega
  refine ⟨p,hChild,?_⟩
  rw [measureReal_def,actual_uniform_forest_root_child_mass N d hN p,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast,hChild,hSize,Nat.cast_sub hSide,Nat.cast_add,Nat.cast_one,
    ←div_eq_inv_mul,sub_div,
    div_self (by positivity : (N : ℝ) + 1 ≠ 0)]

end WP.V5.Brownian.BC.FiniteForestCoding
