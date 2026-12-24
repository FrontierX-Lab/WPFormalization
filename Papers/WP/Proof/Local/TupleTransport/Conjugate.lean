import Papers.WP.Proof.Local.TupleTransport.Subgroup

noncomputable section
set_option autoImplicit false
open Set
open scoped Classical
namespace WP.V5.Local.TupleTransport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.CosetUnfolding WP.V5.Local.FixedTuple

/-- Conjugation by an ACTUAL ambient deck element transports the literal
all-coordinates-in-H event to the literal all-coordinates-in-gHg⁻¹ event. -/
def conjugateMemberTupleEquiv (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    (j : ℕ) (g : Deck Gamma) :
    {a : PrimitiveDeckTuple Gamma j // ∀ i, (a.val i : PSL2) ∈ subgroupPSL Gamma H} ≃
      {a : PrimitiveDeckTuple Gamma j // ∀ i, (g : PSL2)⁻¹*(a.val i : PSL2)*(g : PSL2) ∈ subgroupPSL Gamma H} where
  toFun a := ⟨conjugateTuple Gamma j g a.val,by
    intro i
    simpa [conjugateTuple,mul_assoc] using a.property i⟩
  invFun a := ⟨conjugateTuple Gamma j g⁻¹ a.val,by
    intro i
    simpa [conjugateTuple] using a.property i⟩
  left_inv a := by
    apply Subtype.ext
    exact (conjugateTupleEquiv Gamma j g).left_inv a.val
  right_inv a := by
    apply Subtype.ext
    exact (conjugateTupleEquiv Gamma j g).right_inv a.val

/-- Exact actual primitive ordered-tuple equivalence for a fixed conjugated
root-closed subgroup, no replacement counting object and all arities. -/
def conjugatedSubgroupTupleEquiv (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    (hRoot : ∀ b : Deck Gamma, ∀ m : ℕ, 0 < m → b^m ∈ H → b ∈ H)
    (j : ℕ) (g : Deck Gamma) :
    PrimitiveDeckTuple (subgroupSurface Gamma H) j ≃
      {a : PrimitiveDeckTuple Gamma j // ∀ i, (g : PSL2)⁻¹*(a.val i : PSL2)*(g : PSL2) ∈ subgroupPSL Gamma H} :=
  (primitiveSubgroupTupleEquiv Gamma H hRoot j).trans (conjugateMemberTupleEquiv Gamma H j g)

@[simp] lemma conjugatedSubgroupTupleEquiv_val (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    (hRoot : ∀ b : Deck Gamma, ∀ m : ℕ, 0 < m → b^m ∈ H → b ∈ H)
    (j : ℕ) (g : Deck Gamma) (a : PrimitiveDeckTuple (subgroupSurface Gamma H) j) (i : Fin j) :
    (((conjugatedSubgroupTupleEquiv Gamma H hRoot j g a).val.val i) : PSL2)=
      (g : PSL2)*(a.val i : PSL2)*(g : PSL2)⁻¹ := rfl

/-- EXACT original frame-read tuple compatibility, including arbitrary
frame functions. This is not merely a length/class identification. -/
lemma read_conjugatedSubgroupTuple (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    (hRoot : ∀ b : Deck Gamma, ∀ m : ℕ, 0 < m → b^m ∈ H → b ∈ H)
    (j : ℕ) (g : Deck Gamma) (x : PSL2) (a : PrimitiveDeckTuple (subgroupSurface Gamma H) j) :
    readTuple Gamma j x (conjugatedSubgroupTupleEquiv Gamma H hRoot j g a).val=
      readTuple (subgroupSurface Gamma H) j ((g : PSL2)⁻¹*x) a := by
  funext i
  change x⁻¹*((g : PSL2)*(a.val i : PSL2)*(g : PSL2)⁻¹)*x=
    ((g : PSL2)⁻¹*x)⁻¹*(a.val i : PSL2)*((g : PSL2)⁻¹*x)
  group

lemma window_conjugatedSubgroupTuple (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    (hRoot : ∀ b : Deck Gamma, ∀ m : ℕ, 0 < m → b^m ∈ H → b ∈ H)
    (R : ℝ) (j : ℕ) (g : Deck Gamma) (x : PSL2) (a : PrimitiveDeckTuple (subgroupSurface Gamma H) j) :
    x ∈ windowFrames Gamma R j (conjugatedSubgroupTupleEquiv Gamma H hRoot j g a).val ↔
      (g : PSL2)⁻¹*x ∈ windowFrames (subgroupSurface Gamma H) R j a := by
  change (∀ i, readTuple Gamma j x (conjugatedSubgroupTupleEquiv Gamma H hRoot j g a).val i ∈
    WP.V5.Local.window R) ↔ _
  rw [read_conjugatedSubgroupTuple]
  rfl

end WP.V5.Local.TupleTransport
