import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedGauge
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedPairing
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedLeaves

/-! The actual forest decomposes into retained cubic vertices and
the finite branch at each original boundary slot. A red slot has just
its original folded leaf. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function Classical

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot OrdinaryOffspring CyclicReroot FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry

def finiteEmptyTree : FiniteTree := ⟨.nil,WP.V5.BC.emptyCoordinates⟩

def forestSlotTree (d : FiniteForestSeed) (i : LeafIndex d.1.shape) : FiniteTree :=
  if h : d.1.redLeaf = some i then finiteEmptyTree else d.2.2 ⟨i,h⟩

theorem forestSlotTree_red (d : FiniteForestSeed) (i : LeafIndex d.1.shape)
    (h : d.1.redLeaf = some i) : forestSlotTree d i = finiteEmptyTree := by
  unfold forestSlotTree
  rw [dite_eq_left h]

theorem forestSlotTree_black (d : FiniteForestSeed) (i : LeafIndex d.1.shape)
    (h : d.1.redLeaf ≠ some i) : forestSlotTree d i = d.2.2 ⟨i,h⟩ := by
  unfold forestSlotTree
  rw [dite_eq_right h]

def exactRedPiece (p : PatchShape) (i : LeafIndex p.shape) (h : p.redLeaf = some i) :
    RedPiece p := by
  simp [RedPiece,h]
  exact ()

theorem exactRedPiece_slot (p : PatchShape) (i : LeafIndex p.shape)
    (h : p.redLeaf = some i) : redPieceLeaf p (exactRedPiece p i h) = i := by
  simp [redPieceLeaf,h]

theorem actualRedPiece_slot (p : PatchShape) (r : RedPiece p) :
    p.redLeaf = some (redPieceLeaf p r) := by
  cases h : p.redLeaf with
  | none =>
    have e : RedPiece p = Empty := by simp [RedPiece,h]
    exact Empty.elim (cast e r)
  | some i => simp [redPieceLeaf,h]

def realNodeVertexEquiv (t : FiniteTree) : NodeIndex t.1 ≃ RealChildVertex (.inl t) := by
  let e (i : NodeIndex t.1) : RealChildVertex (.inl t) :=
    ⟨vertexIndexEquiv t (.inr i),Option.some_ne_none _⟩
  refine Equiv.ofBijective e ⟨?_,?_⟩
  · intro a b h
    exact Sum.inr.inj ((vertexIndexEquiv t).injective (congrArg Subtype.val h))
  · intro v
    obtain ⟨i,hi⟩ := (vertexIndexEquiv t).surjective v.val
    cases i with
    | inl i =>
      exact (v.property ((congrArg Subtype.val hi).symm.trans rfl)).elim
    | inr i => exact ⟨i,Subtype.ext hi⟩

theorem realNodeVertexEquiv_val (t : FiniteTree) (i : NodeIndex t.1) :
    (realNodeVertexEquiv t i).val = vertexIndexEquiv t (.inr i) := rfl

theorem realNodeVertexEquiv_root (d : FiniteForestSeed) (p : BlackPort d.1) :
    realNodeVertexEquiv (d.2.2 p) (nodeRootIndex (d.2.2 p).1) =
      firstChildVertex (finiteGraftedData d) p := by
  apply Subtype.ext
  apply Subtype.ext
  change some (nodeAddress (d.2.2 p).1 _) = some []
  rw [nodeRoot_address]

abbrev ForestGraftTag (d : FiniteForestSeed) :=
  CubicIndex d.1.shape ⊕ (Σ i : LeafIndex d.1.shape, NodeIndex (forestSlotTree d i).1)

def forestGraftTagVertex (d : FiniteForestSeed) (z : ForestGraftTag d) :
    GraftVertex (finiteGraftedData d) :=
  match z with
  | .inl c => .inl (.inl c)
  | .inr ⟨i,v⟩ =>
    if h : d.1.redLeaf = some i then .inl (.inr (exactRedPiece d.1 i h))
    else .inr ⟨⟨i,h⟩,realNodeVertexEquiv (d.2.2 ⟨i,h⟩)
      (cast (congrArg (fun t : FiniteTree => NodeIndex t.1) (forestSlotTree_black d i h)) v)⟩

theorem forestGraftTagVertex_red (d : FiniteForestSeed) (i : LeafIndex d.1.shape)
    (h : d.1.redLeaf = some i) (v : NodeIndex (forestSlotTree d i).1) :
    forestGraftTagVertex d (.inr ⟨i,v⟩) = .inl (.inr (exactRedPiece d.1 i h)) := by
  change dite (d.1.redLeaf = some i) _ _ = _
  rw [dite_eq_left h]

theorem forestGraftTagVertex_black (d : FiniteForestSeed) (i : LeafIndex d.1.shape)
    (h : d.1.redLeaf ≠ some i) (v : NodeIndex (forestSlotTree d i).1) :
    forestGraftTagVertex d (.inr ⟨i,v⟩) = .inr ⟨⟨i,h⟩,realNodeVertexEquiv (d.2.2 ⟨i,h⟩)
      (cast (congrArg (fun t : FiniteTree => NodeIndex t.1) (forestSlotTree_black d i h)) v)⟩ := by
  change dite (d.1.redLeaf = some i) _ _ = _
  rw [dite_eq_right h]

theorem forestGraftTagVertex_bijective (d : FiniteForestSeed) :
    Bijective (forestGraftTagVertex d) := by
  constructor
  · rintro (c | ⟨i,a⟩) (z | ⟨j,b⟩) he
    · have h := Sum.inl.inj (Sum.inl.inj he)
      cases h
      rfl
    · change Sum.inl (Sum.inl c) = forestGraftTagVertex d (.inr ⟨j,b⟩) at he
      by_cases hj : d.1.redLeaf = some j
      · rw [forestGraftTagVertex_red d j hj] at he
        cases (Sum.inl.inj he)
      · rw [forestGraftTagVertex_black d j hj] at he
        cases he
    · change forestGraftTagVertex d (.inr ⟨i,a⟩) = Sum.inl (Sum.inl z) at he
      by_cases hi : d.1.redLeaf = some i
      · rw [forestGraftTagVertex_red d i hi] at he
        cases (Sum.inl.inj he)
      · rw [forestGraftTagVertex_black d i hi] at he
        cases he
    · by_cases hi : d.1.redLeaf = some i
      · rw [forestGraftTagVertex_red d i hi] at he
        by_cases hj : d.1.redLeaf = some j
        · obtain rfl : i = j := Option.some.inj (hi.symm.trans hj)
          have hUnit : Subsingleton (NodeIndex (forestSlotTree d i).1) := by
            rw [forestSlotTree_red d i hi]
            change Subsingleton Unit
            infer_instance
          cases Subsingleton.elim a b
          rfl
        · rw [forestGraftTagVertex_black d j hj] at he
          cases he
      · rw [forestGraftTagVertex_black d i hi] at he
        by_cases hj : d.1.redLeaf = some j
        · rw [forestGraftTagVertex_red d j hj] at he
          cases he
        · rw [forestGraftTagVertex_black d j hj] at he
          have hs := Sum.inr.inj he
          obtain rfl : i = j := congrArg (fun x => x.1.val) hs
          have hv := (realNodeVertexEquiv (d.2.2 ⟨i,hi⟩)).injective (heq_iff_eq.mp (Sigma.mk.inj hs).2)
          have hab : a = b := (Equiv.cast _).injective hv
          cases hab
          rfl
  · rintro ((c | r) | ⟨p,v⟩)
    · exact ⟨.inl c,rfl⟩
    · let i := redPieceLeaf d.1 r
      have hi := actualRedPiece_slot d.1 r
      refine ⟨.inr ⟨i,nodeRootIndex (forestSlotTree d i).1⟩,?_⟩
      rw [forestGraftTagVertex_red d i hi]
      rw [Subsingleton.elim (exactRedPiece d.1 i hi) r]
    · let f := congrArg (fun t : FiniteTree => NodeIndex t.1) (forestSlotTree_black d p.val p.property)
      refine ⟨.inr ⟨p.val,cast f.symm ((realNodeVertexEquiv (d.2.2 p)).symm v)⟩,?_⟩
      rw [forestGraftTagVertex_black d p.val p.property]
      change (Sum.inr ⟨p,realNodeVertexEquiv (d.2.2 p)
        (cast f (cast f.symm ((realNodeVertexEquiv (d.2.2 p)).symm v)))⟩ :
        GraftVertex (finiteGraftedData d)) = _
      rw [cast_cast,cast_eq,(realNodeVertexEquiv (d.2.2 p)).apply_symm_apply]

def forestGraftTagEquiv (d : FiniteForestSeed) :
    ForestGraftTag d ≃ GraftVertex (finiteGraftedData d) :=
  Equiv.ofBijective (forestGraftTagVertex d) (forestGraftTagVertex_bijective d)

end WP.V5.Brownian.BC.FiniteForestCoding
