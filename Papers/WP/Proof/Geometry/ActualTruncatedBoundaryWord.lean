import Papers.WP.Proof.Geometry.CyclicArcCircle
import Papers.WP.Proof.Geometry.ActualTruncatedBoundaryIncidence

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.RetainedSides

namespace WP.Topology.CyclicArcCircle

/-- Insert exactly one new edge before each marked original vertex. -/
abbrev RefinedWord (n : ℕ) (p : Fin n → Prop) := Fin n ⊕ {i : Fin n // p i}

variable {n : ℕ} (p : Fin n → Prop)

local instance instDecidablePredFin_wPFormalization : DecidablePred p := Classical.decPred p

instance : Fintype (RefinedWord n p) := Fintype.ofFinite _

def refinedNext : RefinedWord n p → RefinedWord n p
  | .inl j => if h : p (finRotate n j) then .inr ⟨finRotate n j, h⟩
    else .inl (finRotate n j)
  | .inr i => .inl i.val

def refinedPrev : RefinedWord n p → RefinedWord n p
  | .inl j => if h : p j then .inr ⟨j, h⟩ else .inl ((finRotate n).symm j)
  | .inr i => .inl ((finRotate n).symm i.val)

/-- The inverse proves that no side or inserted horocycle is lost. -/
def refinedPermutation : Equiv.Perm (RefinedWord n p) where
  toFun := refinedNext p
  invFun := refinedPrev p
  left_inv a := by
    classical
    cases a with
    | inl j =>
      change refinedPrev p (if h : p (finRotate n j) then .inr ⟨finRotate n j, h⟩
        else .inl (finRotate n j)) = _
      split_ifs with h
      · simp only [refinedPrev, Equiv.symm_apply_apply]
      · simp only [refinedPrev, dite_eq_right h, Equiv.symm_apply_apply]
    | inr i => simp only [refinedNext, refinedPrev, dite_eq_left i.property]
  right_inv a := by
    classical
    cases a with
    | inl j =>
      change refinedNext p (if h : p j then .inr ⟨j, h⟩
        else .inl ((finRotate n).symm j)) = _
      split_ifs with h
      · rfl
      · simp only [refinedNext, Equiv.apply_symm_apply, dite_eq_right h]
    | inr i => simp only [refinedNext, refinedPrev, Equiv.apply_symm_apply,
        dite_eq_left i.property]

@[simp] theorem refinedPermutation_inr (i : {i : Fin n // p i}) :
    refinedPermutation p (.inr i) = .inl i.val := rfl

@[simp] theorem refinedPermutation_inl (j : Fin n) :
    refinedPermutation p (.inl j) =
      if h : p (finRotate n j) then .inr ⟨finRotate n j, h⟩
        else .inl (finRotate n j) := rfl

theorem side_sameCycle_next (j : Fin n) :
    (refinedPermutation p).SameCycle (.inl j) (.inl (finRotate n j)) := by
  classical
  have h := (Equiv.Perm.SameCycle.refl (refinedPermutation p) (.inl j)).apply_right
  by_cases hj : p (finRotate n j)
  · have hh := h.apply_right
    simpa only [refinedPermutation_inl, dite_eq_left hj, refinedPermutation_inr] using hh
  · simpa only [refinedPermutation_inl, dite_eq_right hj] using h

/-- The original full cyclic order, with insertions, is still ONE complete cycle. -/
theorem refinedPermutation_isCycleOn (hn : 2 ≤ n) :
    (refinedPermutation p).IsCycleOn univ := by
  classical
  have hnf (i : Fin n) : finRotate n i ≠ i := by
    apply Equiv.Perm.mem_support.mp
    rw [support_finRotate_of_le hn]
    exact Finset.mem_univ i
  have hrot : (finRotate n).IsCycleOn (Finset.univ : Finset (Fin n)) := by
    refine ⟨(finRotate n).bijOn (fun _ => by simp), ?_⟩
    intro i _ j _
    exact (isCycle_finRotate_of_le hn).isCycleOn.2 (hnf i) (hnf j)
  have hs (i j : Fin n) : (refinedPermutation p).SameCycle (.inl i) (.inl j) := by
    obtain ⟨k, hlt, hk⟩ := hrot.exists_pow_eq (Finset.mem_univ i) (Finset.mem_univ j)
    rw [← hk]
    clear hk hlt
    induction k with
    | zero => simpa using Equiv.Perm.SameCycle.refl (refinedPermutation p) (.inl i)
    | succ k ih =>
      have ht := ih.trans (side_sameCycle_next p ((finRotate n ^ k) i))
      simpa only [pow_succ', Equiv.Perm.mul_apply] using ht
  have ha (a : RefinedWord n p) : ∃ i : Fin n,
      (refinedPermutation p).SameCycle a (.inl i) := by
    cases a with
    | inl i => exact ⟨i, Equiv.Perm.SameCycle.refl _ _⟩
    | inr i => exact ⟨i, by simpa using
        (Equiv.Perm.SameCycle.refl (refinedPermutation p) (.inr i)).apply_right⟩
  refine ⟨(refinedPermutation p).bijOn (fun _ => Iff.rfl), ?_⟩
  intro a _ b _
  obtain ⟨i, hi⟩ := ha a
  obtain ⟨j, hj⟩ := ha b
  exact hi.trans ((hs i j).trans hj.symm)

theorem refinedWord_card : Fintype.card (RefinedWord n p) = n + Nat.card {i // p i} := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (Fin n ⊕ {i // p i}) = _
  rw [Nat.card_sum, Nat.card_fin]

end WP.Topology.CyclicArcCircle

namespace WP.Geometry.HyperbolicDirichlet
open WP.Topology.CyclicArcCircle

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
variable (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ)
variable (hf : OrbitSurface.area Γ univ ≠ ⊤)

/-- Exactly n genuine retained geodesic arcs and Ni genuine horocycle arcs.
Finite vertices contribute no constant edge. -/
abbrev ActualBoundaryPiece := RefinedWord (dirichletVertices Γ o F).card
  (fun i => ‖orderedDirichletVertex Γ o F hD i‖ = 1)

def actualBoundaryNext : Equiv.Perm (ActualBoundaryPiece Γ o F hD) :=
  refinedPermutation _

def actualBoundaryArc (a : ActualBoundaryPiece Γ o F hD) : unitInterval → ℍ :=
  match a with
  | .inl j => retainedSideArc Γ o F hD P q δ hq hδ hf j
  | .inr i => framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
      (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
      (idealCornerLeft Γ o F hD i (P i)) (idealCornerRight Γ o F hD i (P i))

@[simp] theorem actualBoundaryArc_side (j : Fin (dirichletVertices Γ o F).card) :
    actualBoundaryArc Γ o F hD P q δ hq hδ hf (.inl j) =
      retainedSideArc Γ o F hD P q δ hq hδ hf j := rfl

@[simp] theorem actualBoundaryArc_horocycle (i : ActualIdealIndex Γ o F hD) :
    actualBoundaryArc Γ o F hD P q δ hq hδ hf (.inr i) =
      framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
        (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
        (idealCornerLeft Γ o F hD i (P i)) (idealCornerRight Γ o F hD i (P i)) := rfl

theorem actualBoundaryPiece_card : Fintype.card (ActualBoundaryPiece Γ o F hD) =
    (dirichletVertices Γ o F).card + Nat.card (ActualIdealIndex Γ o F hD) :=
  refinedWord_card _

include hf in
theorem actualBoundaryPiece_card_ge_three : 3 ≤ Fintype.card (ActualBoundaryPiece Γ o F hD) := by
  rw [actualBoundaryPiece_card]
  have hn := three_le_dirichletVertices_card Γ hf o F hD
  omega

include hf in
theorem actualBoundaryNext_isCycleOn : (actualBoundaryNext Γ o F hD).IsCycleOn univ := by
  apply refinedPermutation_isCycleOn
  have hn := three_le_dirichletVertices_card Γ hf o F hD
  omega

theorem continuous_actualBoundaryArc (a : ActualBoundaryPiece Γ o F hD) :
    Continuous (actualBoundaryArc Γ o F hD P q δ hq hδ hf a) := by
  cases a with
  | inl j => exact continuous_retainedSideArc Γ o F hD P q δ hq hδ hf j
  | inr i => exact continuous_framedHorocycleArc _ _ _ _ _

set_option maxHeartbeats 1000000 in
-- Dependent endpoint transport unfolds actual ideal-subtype branches at closing indices.
/-- Actual endpoint joining: finite corners join directly, and ideal corners insert
exactly their r-to-l oriented horocycle. The closing edge uses the same rule. -/
theorem actualBoundaryArc_join (a : ActualBoundaryPiece Γ o F hD) :
    actualBoundaryArc Γ o F hD P q δ hq hδ hf a 1 =
      actualBoundaryArc Γ o F hD P q δ hq hδ hf (actualBoundaryNext Γ o F hD a) 0 := by
  classical
  cases a with
  | inl j =>
    rw [actualBoundaryArc_side]
    erw [retainedSideArc_one Γ o F hD P q δ hq hδ hf j]
    change _ = actualBoundaryArc _ _ _ _ _ _ _ _ _ _
      (if h : ‖orderedDirichletVertex Γ o F hD (finRotate _ j)‖ = 1
        then .inr ⟨finRotate _ j, h⟩ else .inl (finRotate _ j)) 0
    split_ifs with hj
    · rw [actualBoundaryArc_horocycle]
      simpa only [Equiv.symm_apply_apply] using
        ideal_corner_previous_endpoint Γ o F hD P q δ hq hδ hf ⟨finRotate _ j, hj⟩
    · erw [actualBoundaryArc_side,
        retainedSideArc_zero Γ o F hD P q δ hq hδ hf (finRotate _ j)]
      have hk : ‖orderedDirichletVertex Γ o F hD (finRotate _ j)‖ < 1 :=
        (dirichletVertices_norm_le_one Γ hf o F hD _
          (dirichletVertexEnumeration Γ o F hD _).2).lt_of_ne hj
      simpa only [Equiv.symm_apply_apply] using
        finite_corner_retained_endpoints Γ o F hD P q δ hq hδ hf (finRotate _ j) hk
  | inr i =>
    simp only [actualBoundaryNext, refinedPermutation_inr, actualBoundaryArc_horocycle,
      actualBoundaryArc_side]
    erw [retainedSideArc_zero Γ o F hD P q δ hq hδ hf i]
    exact (ideal_corner_next_endpoint Γ o F hD P q δ hq hδ hf i).symm

end WP.Geometry.HyperbolicDirichlet
