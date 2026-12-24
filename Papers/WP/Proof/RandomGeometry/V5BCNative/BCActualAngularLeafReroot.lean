import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualAngularCyclicLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalKestenLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.ActualMeasure
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteTreeReflection

/-! True boundary labels at all cyclic rootings and their reflected ports. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.CyclicReroot

open MeasureTheory Common HeadBlob VertexRoot OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry

theorem actualBlackMutantPhysicalLabelIncrement_eq_angularLeafLabel (d : BlackMutantRootSeed) :
    actualBlackMutantPhysicalLabelIncrement d = angularLeafLabel d.1.shape d.2.1 d.2.2.val.val := by
  rcases d with ⟨p,x,⟨⟨j,hj⟩,hn⟩⟩
  cases j with
  | inl u => cases u; exact (hn rfl).elim
  | inr j =>
    let t : FiniteTree := ⟨p.shape,x⟩
    change ((traceFrom (.inl t) (.finite (decode p.shape x), 0)
      (nodeAddress p.shape (embedLeafNode p.shape j))).map Prod.snd).getD 0 =
        angularLeafNodeLabel p.shape x j
    rw [traceFrom_angularLeafNodeLabel]
    simp

/-- Carry any actual boundary port through a specified number of genuine angular root shifts. -/
def angularRotatedLeaf :
    (n : ℕ) → (d : RootBlobSeed) → LeafIndex d.1.shape →
      LeafIndex ((successorRootBlob^[n]) d).1.shape
  | 0, _, i => i
  | n + 1, d, i =>
    cast (congrArg (fun d : RootBlobSeed => LeafIndex d.1.shape)
      (Function.iterate_succ_apply successorRootBlob n d).symm)
      (angularRotatedLeaf n (successorRootBlob d) (successorLeafEquiv d.1.shape i))

private theorem angularRootRotation_step (n : ℕ) (d : RootBlobSeed) :
    (successorRootBlob^[n+1]) d = (successorRootBlob^[n]) (successorRootBlob d) :=
  Function.iterate_succ_apply successorRootBlob n d

/-- The genuine cyclic angular rotation preserves the angular patch law at any fixed number
of root shifts. -/
theorem angularRootRotation_measurePreserving (n : ℕ) :
    MeasurePreserving (successorRootBlob^[n]) rootPatchMeasure rootPatchMeasure :=
  successorRootBlob_rootPatch_measurePreserving.iterate n

theorem angularRootRotation_numLeaves (n : ℕ) (d : RootBlobSeed) :
    ((successorRootBlob^[n]) d).1.shape.numLeaves = d.1.shape.numLeaves := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [angularRootRotation_step, ih]
    exact successor_numLeaves d.1.shape

private theorem angularRank_step (s : Shape) (i : LeafIndex s) :
    (leafOrder (successorShape s) (successorLeafEquiv s i)).val =
      if (leafOrder s i).val = 0 then s.numLeaves else (leafOrder s i).val - 1 := by
  rw [successorLeafOrdered_rank]
  rcases i with u | i
  · cases u
    rw [leafOrder_incoming, inverseRotate_incoming]
    rfl
  · rw [inverseRotate_nonroot, leafOrder_nonroot_val]
    simp

private theorem angularLeafRank_cast {d e : RootBlobSeed} (h : d = e) (i : LeafIndex d.1.shape) :
    (leafOrder e.1.shape (cast (congrArg (fun z : RootBlobSeed => LeafIndex z.1.shape) h) i)).val =
      (leafOrder d.1.shape i).val := by
  subst e
  rfl

private theorem angularRotatedLeaf_rank_step (n : ℕ) (d : RootBlobSeed) (i : LeafIndex d.1.shape) :
    (leafOrder _ (angularRotatedLeaf (n + 1) d i)).val =
      (leafOrder _ (angularRotatedLeaf n (successorRootBlob d)
        (successorLeafEquiv d.1.shape i))).val := by
  exact angularLeafRank_cast (angularRootRotation_step n d).symm _

theorem angularRotatedLeaf_rank_sub (n : ℕ) (d : RootBlobSeed) (i : LeafIndex d.1.shape)
    (h : n ≤ (leafOrder d.1.shape i).val) :
    (leafOrder _ (angularRotatedLeaf n d i)).val = (leafOrder d.1.shape i).val - n := by
  induction n generalizing d with
  | zero => exact (Nat.sub_zero _).symm
  | succ n ih =>
    rw [angularRotatedLeaf_rank_step]
    have hs := angularRank_step d.1.shape i
    have hne : (leafOrder d.1.shape i).val ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hs
    rw [ih _ _ (by change n ≤ (leafOrder (successorShape d.1.shape) _).val; omega)]
    change (leafOrder (successorShape d.1.shape) (successorLeafEquiv d.1.shape i)).val - n = _
    omega

theorem angularRotatedLeaf_rank_incoming (n : ℕ) (d : RootBlobSeed)
    (h : n < d.1.shape.numLeaves) :
    (leafOrder _ (angularRotatedLeaf (n + 1) d (Sum.inl ()))).val = d.1.shape.numLeaves - n := by
  rw [angularRotatedLeaf_rank_step]
  have hr : (leafOrder (successorShape d.1.shape)
      (successorLeafEquiv d.1.shape (Sum.inl ()))).val = d.1.shape.numLeaves := by
    rw [angularRank_step, leafOrder_incoming]
    rfl
  rw [angularRotatedLeaf_rank_sub _ _ _ (by
    change n ≤ (leafOrder (successorShape d.1.shape) _).val
    rw [hr]
    omega)]
  exact congrArg (fun k => k - n) hr

/-- When the selected port is passed in the cyclic scan its rank wraps once. -/
theorem angularRotatedLeaf_rank_wrap (n : ℕ) (d : RootBlobSeed) (i : LeafIndex d.1.shape)
    (hi : (leafOrder d.1.shape i).val < n) (hn : n ≤ d.1.shape.numLeaves) :
    (leafOrder _ (angularRotatedLeaf n d i)).val =
      d.1.shape.numLeaves + 1 + (leafOrder d.1.shape i).val - n := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    rcases i with u | i
    · cases u
      rw [angularRotatedLeaf_rank_incoming n d (by omega), leafOrder_incoming]
      omega
    · rw [angularRotatedLeaf_rank_step]
      have hs := angularRank_step d.1.shape (Sum.inr i)
      have hp : 1 + (leafNodeOrder d.1.shape i).val ≠ 0 := by omega
      simp only [leafOrder_nonroot_val, hp, ↓reduceIte, Nat.add_sub_cancel_left] at hs
      have he : (successorRootBlob d).1.shape.numLeaves = d.1.shape.numLeaves :=
        successor_numLeaves _
      have hr : (leafOrder (successorRootBlob d).1.shape
          (successorLeafEquiv d.1.shape (Sum.inr i))).val = (leafNodeOrder _ i).val := hs
      have help := ih (successorRootBlob d) (successorLeafEquiv d.1.shape (Sum.inr i))
        (by rw [hr]; rw [leafOrder_nonroot_val] at hi; omega) (by omega)
      rw [help, leafOrder_nonroot_val]
      omega

private theorem angularRotatedLeaf_red_cast {e e' : RootBlobSeed} (h : e = e')
    (S : Type) (r : Option S) (f : S → LeafIndex e.1.shape)
    (hr : e.1.redLeaf = r.map f) :
    e'.1.redLeaf = r.map (fun i =>
      cast (congrArg (fun d : RootBlobSeed => LeafIndex d.1.shape) h) (f i)) := by
  subst e'
  exact hr

/-- The original red boundary index follows the same map as all physical leaves. -/
theorem angularRootRotation_redLeaf (n : ℕ) (d : RootBlobSeed) :
    ((successorRootBlob^[n]) d).1.redLeaf = d.1.redLeaf.map (angularRotatedLeaf n d) := by
  induction n generalizing d with
  | zero => change d.1.redLeaf = d.1.redLeaf.map id; simp
  | succ n ih =>
    apply angularRotatedLeaf_red_cast (angularRootRotation_step n d).symm
    rw [ih (successorRootBlob d)]
    change (d.1.redLeaf.map (successorLeafEquiv d.1.shape)).map _ = _
    rw [Option.map_map]
    rfl

private theorem angularLeafLabel_cast {d e : RootBlobSeed} (h : d = e) (i : LeafIndex d.1.shape) :
    angularLeafLabel e.1.shape e.2
        (cast (congrArg (fun z : RootBlobSeed => LeafIndex z.1.shape) h) i) =
      angularLeafLabel d.1.shape d.2 i := by
  subst e
  rfl

private theorem angularRotatedLeaf_label_step (n : ℕ) (d : RootBlobSeed) (i : LeafIndex d.1.shape) :
    angularLeafLabel ((successorRootBlob^[n+1]) d).1.shape ((successorRootBlob^[n+1]) d).2
        (angularRotatedLeaf (n + 1) d i) =
      angularLeafLabel ((successorRootBlob^[n]) (successorRootBlob d)).1.shape
        ((successorRootBlob^[n]) (successorRootBlob d)).2
        (angularRotatedLeaf n (successorRootBlob d) (successorLeafEquiv d.1.shape i)) := by
  exact angularLeafLabel_cast (angularRootRotation_step n d).symm _

theorem angularRootRotation_label_difference (n : ℕ) (d : RootBlobSeed)
    (hfree : StrictAdmissible 0 d.1.shape d.2) (i j : LeafIndex d.1.shape) :
    angularLeafLabel ((successorRootBlob^[n]) d).1.shape ((successorRootBlob^[n]) d).2
        (angularRotatedLeaf n d j) -
      angularLeafLabel ((successorRootBlob^[n]) d).1.shape ((successorRootBlob^[n]) d).2
        (angularRotatedLeaf n d i) =
      angularLeafLabel d.1.shape d.2 j - angularLeafLabel d.1.shape d.2 i := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [angularRotatedLeaf_label_step, angularRotatedLeaf_label_step,
      ih (successorRootBlob d) (successorCoordinates_free d.1.shape d.2 0 hfree)]
    exact successor_angularLeafLabel_difference d.1.shape d.2 hfree i j

/-- Rotating by a marked port's true planar rank makes it the root. The physical
old root acquires the negative of the original signed label at that port. -/
theorem angularRootRotation_at_port_reverses_label (d : RootBlobSeed)
    (hfree : StrictAdmissible 0 d.1.shape d.2) (j : LeafIndex d.1.shape) :
    let n := (leafOrder d.1.shape j).val
    let e := (successorRootBlob^[n]) d
    angularRotatedLeaf n d j = Sum.inl () ∧
      angularLeafLabel e.1.shape e.2 (angularRotatedLeaf n d (Sum.inl ())) =
        -angularLeafLabel d.1.shape d.2 j := by
  dsimp only
  let n := (leafOrder d.1.shape j).val
  let e := (successorRootBlob^[n]) d
  have hr : (leafOrder e.1.shape (angularRotatedLeaf n d j)).val = 0 := by
    rw [angularRotatedLeaf_rank_sub n d j le_rfl]
    exact Nat.sub_self _
  have hin : angularRotatedLeaf n d j = Sum.inl () :=
    (leafOrder e.1.shape).injective (Fin.ext (hr.trans (leafOrder_incoming e.1.shape).symm))
  refine ⟨hin,?_⟩
  have h := angularRootRotation_label_difference n d hfree (Sum.inl ()) j
  rw [hin] at h
  change 0 - angularLeafLabel e.1.shape e.2 (angularRotatedLeaf n d (Sum.inl ())) =
    angularLeafLabel d.1.shape d.2 j - 0 at h
  linarith

/-- Reflection transports leaf indices by recursively swapping the two children. -/
def reflectedLeafNodeEquiv : (s : Shape) → LeafNodeIndex s ≃ LeafNodeIndex (reflectedShape s)
  | .nil => Equiv.refl _
  | .node () l r =>
    (Equiv.sumCongr (reflectedLeafNodeEquiv l) (reflectedLeafNodeEquiv r)).trans
      (Equiv.sumComm _ _)

def reflectedLeafEquiv (s : Shape) : LeafIndex s ≃ LeafIndex (reflectedShape s) :=
  Equiv.sumCongr (Equiv.refl Unit) (reflectedLeafNodeEquiv s)

theorem reflectedLeafNodeEquiv_rank (s : Shape) (i : LeafNodeIndex s) :
    (leafNodeOrder (reflectedShape s) (reflectedLeafNodeEquiv s i)).val =
      s.numLeaves - ((leafNodeOrder s i).val + 1) := by
  induction s with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    rcases i with i | i
    · change (leafNodeOrder (.node () (reflectedShape r) (reflectedShape l))
        (Sum.inr (reflectedLeafNodeEquiv l i))).val =
          (l.numLeaves + r.numLeaves) - ((leafNodeOrder (.node () l r) (Sum.inl i)).val + 1)
      rw [leafNodeOrder_right_val, leafNodeOrder_left_val, hl, reflectedShape_numLeaves]
      have := (leafNodeOrder l i).isLt
      omega
    · change (leafNodeOrder (.node () (reflectedShape r) (reflectedShape l))
        (Sum.inl (reflectedLeafNodeEquiv r i))).val =
          (l.numLeaves + r.numLeaves) - ((leafNodeOrder (.node () l r) (Sum.inr i)).val + 1)
      rw [leafNodeOrder_left_val, leafNodeOrder_right_val, hr]
      omega

/-- Reflection reverses the ranks of all outgoing boundary ports. -/
theorem reflectedLeafEquiv_rank (s : Shape) (i : LeafIndex s) :
    (leafOrder (reflectedShape s) (reflectedLeafEquiv s i)).val =
      if (leafOrder s i).val = 0 then 0 else s.numLeaves + 1 - (leafOrder s i).val := by
  rcases i with i | i
  · cases i
    change (leafOrder (reflectedShape s) (Sum.inl ())).val = _
    simp only [leafOrder_incoming, ↓reduceIte]
  · change (leafOrder (reflectedShape s) (Sum.inr (reflectedLeafNodeEquiv s i))).val = _
    rw [leafOrder_nonroot_val, reflectedLeafNodeEquiv_rank, leafOrder_nonroot_val]
    have hi := (leafNodeOrder s i).isLt
    have hpos : 1 + (leafNodeOrder s i).val ≠ 0 := by omega
    simp only [hpos, ↓reduceIte]
    omega

theorem reflectedLeafNodeEquiv_label (s : Shape) (x : Coordinates s) (i : LeafNodeIndex s) :
    angularLeafNodeLabel (reflectedShape s) (reflectedCoordinates s x)
        (reflectedLeafNodeEquiv s i) =
      angularLeafNodeLabel s x i := by
  induction s with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    let y := reflectedCoordinates (.node () l r) x
    have h := reflected_branch_coordinates l r x
    change WP.V5.BC.splitBranch (reflectedShape r) (reflectedShape l) y = _ at h
    rw [WP.V5.BC.splitBranch_apply] at h
    have ha : firstAngles (reflectedShape r) (reflectedShape l) y = (firstAngles l r x).swap :=
      congrArg Prod.fst h
    have hL : leftCoordinates (reflectedShape r) (reflectedShape l) y =
        reflectedCoordinates r (rightCoordinates l r x) := congrArg (fun z => z.2.1) h
    have hR : rightCoordinates (reflectedShape r) (reflectedShape l) y =
        reflectedCoordinates l (leftCoordinates l r x) := congrArg (fun z => z.2.2) h
    rcases i with i | i
    · change rightLabelIncrement (firstAngles _ _ y).1 (firstAngles _ _ y).2 +
        angularLeafNodeLabel (reflectedShape l) (rightCoordinates _ _ y)
          (reflectedLeafNodeEquiv l i) = _
      rw [ha, hR, hl]
      simp only [angularLeafNodeLabel, rightLabelIncrement, leftLabelIncrement,
        Prod.fst_swap, Prod.snd_swap, add_comm (firstAngles l r x).2 (firstAngles l r x).1]
    · change leftLabelIncrement (firstAngles _ _ y).1 (firstAngles _ _ y).2 +
        angularLeafNodeLabel (reflectedShape r) (leftCoordinates _ _ y)
          (reflectedLeafNodeEquiv r i) = _
      rw [ha, hL, hr]
      simp only [angularLeafNodeLabel, rightLabelIncrement, leftLabelIncrement,
        Prod.fst_swap, Prod.snd_swap, add_comm (firstAngles l r x).2 (firstAngles l r x).1]

theorem reflectedLeafEquiv_label (s : Shape) (x : Coordinates s) (i : LeafIndex s) :
    angularLeafLabel (reflectedShape s) (reflectedCoordinates s x) (reflectedLeafEquiv s i) =
      angularLeafLabel s x i := by
  cases i with
  | inl _ => rfl
  | inr i => exact reflectedLeafNodeEquiv_label s x i

end WP.V5.Brownian.BC.CyclicReroot
