import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPorts.LeafMate
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! A black polygon port's unique actual neighbor is a physical patch
vertex. The degenerate one-edge red blob is retained explicitly. -/
noncomputable section
namespace WP.V5.Brownian.BC.ComponentPorts
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentAdmissible ComponentCuts ComponentOriginal ComponentColors

theorem black_leafMate_interior (p : PatchShape) (hp : 0<associatedCount p) (i : BlackPort p) :
    IsInterior p (leafMate p.shape i.val).1 := by
  rcases p with ⟨s,red⟩
  by_cases hs : s=.nil
  · subst s
    cases red with
    | none =>
      have hz : associatedCount ⟨.nil,none⟩=0 := by rw [associatedCount_eq]; rfl
      omega
    | some r =>
      rcases i with ⟨i,hi⟩
      cases r with
      | inl r =>
        cases r
        cases i with
        | inl i => cases i; exact (hi rfl).elim
        | inr i =>
          cases i
          rw [leafMate_nil_terminal]
          exact (isInterior_leaf_iff ⟨.nil,some (Sum.inl ())⟩ (Sum.inl ())).mpr rfl
      | inr r =>
        cases r
        cases i with
        | inl i =>
          cases i
          rw [leafMate_nil_incoming]
          exact (isInterior_leaf_iff ⟨.nil,some (Sum.inr ())⟩ (Sum.inr ())).mpr rfl
        | inr i => cases i; exact (hi rfl).elim
  · obtain ⟨c,hc⟩ := leafMate_cubic s hs i.val
    rw [hc]
    exact isInterior_cubic ⟨s,red⟩ c

end WP.V5.Brownian.BC.ComponentPorts
