import Papers.WP.Proof.Local.FixedTuple.Conjugation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped Classical
namespace WP.V5.Local.TupleTransport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.CosetUnfolding
open WP.V5.Local.RootWindow WP.V5.Local.FixedTuple

/-- The actual ordered primitive subgroup tuple embeds coordinatewise into
its actual ambient PSL group. The ordinary root-closure condition is explicit
for this GENERIC algebraic construction and discharged in the source theorem. -/
def includePrimitiveTuple (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    (hRoot : ∀ b : Deck Gamma, ∀ m : ℕ, 0 < m → b^m ∈ H → b ∈ H)
    (j : ℕ) (a : PrimitiveDeckTuple (subgroupSurface Gamma H) j) : PrimitiveDeckTuple Gamma j :=
  ⟨fun i => ⟨(a.val i : PSL2),subgroupPSL_le Gamma H (a.val i).property⟩,by
    constructor
    · intro i k he
      apply a.property.1
      exact Subtype.ext (congrArg (fun b : Deck Gamma => (b : PSL2)) he)
    · intro i
      exact ((primitive_subgroup_iff Gamma H hRoot (a.val i : PSL2)).mp (a.property.2 i)).1⟩

/-- Restriction to the literal subgroup needs only actual coordinate
membership; distinctness is inherited from the original ordered tuple. -/
def restrictPrimitiveTuple (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    (j : ℕ) (a : PrimitiveDeckTuple Gamma j)
    (ha : ∀ i, (a.val i : PSL2) ∈ subgroupPSL Gamma H) :
    PrimitiveDeckTuple (subgroupSurface Gamma H) j :=
  ⟨fun i => ⟨(a.val i : PSL2),ha i⟩,by
    constructor
    · intro i k he
      apply a.property.1
      exact Subtype.ext (congrArg (fun b : Deck (subgroupSurface Gamma H) => (b : PSL2)) he)
    · intro i
      refine ⟨ha i,(a.property.2 i).2.1,?_⟩
      intro b hb m hm he
      exact (a.property.2 i).2.2 b (subgroupPSL_le Gamma H hb) m hm he⟩

/-- Genuine equivalence on actual primitive ordered tuples, all orders
including zero, retaining both orientations and parabolics. No arbitrary
input tuple injectivity or replacement counting measure is imposed. -/
def primitiveSubgroupTupleEquiv (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    (hRoot : ∀ b : Deck Gamma, ∀ m : ℕ, 0 < m → b^m ∈ H → b ∈ H) (j : ℕ) :
    PrimitiveDeckTuple (subgroupSurface Gamma H) j ≃
      {a : PrimitiveDeckTuple Gamma j // ∀ i, (a.val i : PSL2) ∈ subgroupPSL Gamma H} where
  toFun a := ⟨includePrimitiveTuple Gamma H hRoot j a,fun i => (a.val i).property⟩
  invFun a := restrictPrimitiveTuple Gamma H j a.val a.property
  left_inv a := by
    apply Subtype.ext
    funext i
    exact Subtype.ext rfl
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact Subtype.ext rfl

end WP.V5.Local.TupleTransport
