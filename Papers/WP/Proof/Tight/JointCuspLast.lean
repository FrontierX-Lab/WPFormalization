import Papers.WP.Proof.Tight.JointCuspCylinder

/-! Filling all but one puncture of the sphere kills the final peripheral too. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspLast
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open scoped unitInterval
open CuspOrient CuspStraight CuspAtlas CuspPassage CuspSecant
open WP.V5.Local.Statements CuspPartition CuspInner
open CuspLens
open PantsTree PantsVertex WP.V5.CutComponentFamily

variable {n r : ℕ} {R : CofiniteSurfaceGroup}

lemma exit_edge (A : MulticurveCutData n r) (h : A.ConnectedWithin Finset.univ)
    (v : Fin A.components) (U : Finset (Fin A.components)) (hv : v ∈ U) (hu : U ≠ Finset.univ) :
    ∃ e ∈ Finset.univ, ∃ s : Fin 2, A.edgeVertex (e, s.rev) ∈ U ∧
      A.edgeVertex (e, s) ∉ U ∧ A.edgeVertex (e, s) ∈ Finset.univ := by
  obtain ⟨x, hx, hx'⟩ := Finset.exists_of_ssubset
    (show U ⊂ Finset.univ from Finset.ssubset_univ_iff.mpr hu)
  have hp := h.2 v (Finset.mem_univ v) x hx
  clear hx
  induction hp with
  | refl => exact (hx' hv).elim
  | @tail a b _ h ih =>
    by_cases ha : a ∈ U
    · obtain ⟨_, _, f, ⟨h₀, h₁⟩|⟨h₀, h₁⟩⟩ := h
      · exact ⟨f, Finset.mem_univ _, 1, h₀.symm ▸ ha, h₁.symm ▸ hx', Finset.mem_univ _⟩
      exact ⟨f, Finset.mem_univ _, 0, h₀.symm ▸ ha, h₁.symm ▸ hx', Finset.mem_univ _⟩
    exact ih ha

theorem tree (A : MulticurveCutData n r) (h : A.ConnectedWithin Finset.univ)
    (hc : r + 1 = A.components) (w : Fin n ⊕ Fin r → ℕ) (ht : Triangle A w)
    (i : Fin n) (h₀ : ∀ j, j ≠ i → w (.inl j) = 0) : w (.inl i) = 0 := by
  let v := A.cuspVertex i
  have hv := ht v (.inl ⟨i, rfl⟩)
  change 2 * w (.inl i) ≤ around A w v at hv
  have h₁ := root_sum Finset.univ Finset.univ (fun e s => A.edgeVertex (e, s))
    (around A w) (fun e => 2 * w (.inr e)) v (Finset.mem_univ _) (by simpa using hc)
    (fun e _ s => ht _ (.inr ⟨(e, s), rfl⟩)) (fun U _ => exit_edge A h v U)
  rw [incidences] at h₁
  simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h₁
  rw [Finset.sum_eq_single i (fun j _ hj => h₀ j hj) (fun h => (h (Finset.mem_univ i)).elim)]
    at h₁
  omega

set_option maxHeartbeats 1800000 in
-- The connected full pants tree has exactly one fewer edge than vertices.
theorem one (P : PeripheralSystem R.val (n + 1)) (D : ReferencePants R P 0) :
    word P 1 (P.generator 0) = word P 1 1 := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let K := actualReferencePantsCut R l P D
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  have hg := actual_reference_geometricGenus R l hf P D
  have hT := actual_full_rank_native_cut_trivalent l.group K.classes K.injective K.simple
    K.disjoint hf β hg D.stable rfl
  let A := cutData l.group K.classes K.injective K.simple K.disjoint hf β
  have hχ := cut_euler l.group K.classes K.injective K.simple K.disjoint hf β
  rw [CompleteFiniteType.completeBorderedGeometry_genus, hg] at hχ
  have hA (c) : A.genus c = 0 := (hT c).1
  change (∑ a, A.genus a) + pantsDimension 0 (n + 1) + 1 = 0 + A.components at hχ
  simp only [hA, Finset.sum_const_zero, zero_add] at hχ
  have ht := native R l K.classes K.injective K.simple K.disjoint hf P hT 1 0
  have hc := cut_connected l.group K.classes K.injective K.simple K.disjoint hf β
  have hw := tree A hc hχ _ ht 0 (fun j hj => PrunedWeights.free P 1 0 j
    (show 1 ≤ j.val by exact Nat.one_le_iff_ne_zero.mpr (fun h => hj (Fin.ext h))))
  by_contra hn
  exact (positive P 1 0 hn).ne' hw

theorem final_end (P : PeripheralSystem R.val n) (D : ReferencePants R P 0)
    (N : Subgroup (Deck R.val)) [N.Normal] (i : Fin n)
    (h : ∀ j, j ≠ i → P.generator j ∈ N) : P.generator i ∈ N := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := Equiv.swap 0 i
    have he : e 0 = i := Equiv.swap_apply_left _ _
    let Q := CuspMask.rename P e
    have hn (u : Fin (n + 1)) (hu : 1 ≤ u.val) : Q.generator u ∈ N := by
      apply h
      rw [← he]
      exact e.injective.ne (fun h => by simp [h] at hu)
    have hw := one Q (reindexReferencePants P e D)
    rw [← he]
    exact (CuspSmallKernel.invariant Q 1 N hn hw).mpr N.one_mem

end WP.V5.GenuineChildCut.CuspLast
end
