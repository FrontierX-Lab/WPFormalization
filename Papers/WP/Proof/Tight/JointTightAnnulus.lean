import Papers.WP.Proof.Tight.JointCuspLast

/-! One or two surviving edges of a planar component after filling. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAnnulus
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

open CuspLast

theorem tree (A : MulticurveCutData n r) (h : A.ConnectedWithin Finset.univ)
    (hc : r + 1 = A.components) (w : Fin n ⊕ Fin r → ℕ) (ht : Triangle A w)
    (i : Fin n) : w (.inl i) ≤ ∑ j, if j ≠ i then w (.inl j) else 0 := by
  let v := A.cuspVertex i
  have hv := ht v (.inl ⟨i, rfl⟩)
  change 2 * w (.inl i) ≤ around A w v at hv
  have h₁ := root_sum Finset.univ Finset.univ (fun e s => A.edgeVertex (e, s))
    (around A w) (fun e => 2 * w (.inr e)) v (Finset.mem_univ _) (by simpa using hc)
    (fun e _ s => ht _ (.inr ⟨(e, s), rfl⟩)) (fun U _ => exit_edge A h v U)
  rw [incidences] at h₁
  simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h₁
  have hu : (∑ j, w (.inl j)) = w (.inl i) + ∑ j, if j ≠ i then w (.inl j) else 0 := by
    calc
      _ = ∑ j, ((if j = i then w (.inl i) else 0) +
          if j ≠ i then w (.inl j) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i <;> simp [hji]
      _ = _ := by simp [Finset.sum_add_distrib]
  omega

set_option maxHeartbeats 1800000 in
-- The connected full pants tree has exactly one fewer edge than vertices.
theorem comparison (P : PeripheralSystem R.val n) (D : ReferencePants R P 0)
    (m : ℕ) (i j : Fin n) (hn : word P m (P.generator j) ≠ word P m 1)
    (h : ∀ d : Fin n, d ≠ j → d = i ∨ m ≤ d.val) :
    i ≠ j ∧ word P m (P.generator j) = word P m (P.generator i) := by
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
  change (∑ a, A.genus a) + pantsDimension 0 n + 1 = 0 + A.components at hχ
  simp only [hA, Finset.sum_const_zero, zero_add] at hχ
  have ht := native R l K.classes K.injective K.simple K.disjoint hf P hT m i
  have hc := cut_connected l.group K.classes K.injective K.simple K.disjoint hf β
  exact inherited P m i (fun d => d ≠ j) _ (tree A hc hχ _ ht j) h hn

lemma collapse {m : ℕ} (P : PeripheralSystem R.val (m + n)) (D : ReferencePants R P 0)
    (d : Fin m) (hm : m ≤ 2)
    (hn : word P m (P.generator (d.castAdd n)) ≠ word P m 1) :
    ∃ e : Fin m, e ≠ d ∧ word P m (P.generator (d.castAdd n)) =
      word P m (P.generator (e.castAdd n)) := by
  by_cases h : ∃ i : Fin m, i ≠ d
  · obtain ⟨i, hi⟩ := h
    refine ⟨i, hi, (comparison P D m (i.castAdd n) (d.castAdd n) hn ?_).2⟩
    intro u hu
    simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd] at hu hi ⊢
    omega
  have he := (comparison P D m (d.castAdd n) (d.castAdd n) hn (by
    intro i hi
    by_cases h₁ : m ≤ i.val
    · exact Or.inr h₁
    have he : (⟨i.val, by omega⟩ : Fin m) = d :=
       Classical.byContradiction fun h' => h ⟨_, h'⟩
    exact Or.inl (Fin.ext (congrArg (fun x : Fin m => x.val) he)))).1
  exact (he rfl).elim

end WP.V5.GenuineChildCut.TightAnnulus
end
