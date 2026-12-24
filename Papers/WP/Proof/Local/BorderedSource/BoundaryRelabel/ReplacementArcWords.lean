import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-! The four arcs of a two-crossing replacement give the two path words
with one shared peripheral factor, in the native multiplication convention. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.BoundaryRelabelProposal

variable {X : Type*} [TopologicalSpace X] {p q : X}

/-- Following the second arc backwards and the first arc forwards gives
a closed path based at their common terminal point. -/
def replacementArcClass (a b : Path p q) : FundamentalGroup X q :=
  (Path.Homotopic.Quotient.mk b).symm.trans (Path.Homotopic.Quotient.mk a)

private theorem replacementArcClass_mul (a b c : Path p q) :
    replacementArcClass a b * replacementArcClass b c = replacementArcClass a c := by
  let A := Path.Homotopic.Quotient.mk a
  let B := Path.Homotopic.Quotient.mk b
  let C := Path.Homotopic.Quotient.mk c
  rw [FundamentalGroup.mul_def]
  change (C.symm.trans B).trans (B.symm.trans A) = C.symm.trans A
  rw [Path.Homotopic.Quotient.trans_assoc,←Path.Homotopic.Quotient.trans_assoc B B.symm A,
    Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans]

/-- Under any actual deck readout, the two old/new paths across the
same four arcs have the original shared-factor words. -/
theorem replacement_arc_words {G : Type*} [Group G]
    (D : FundamentalGroup X q →* G) (a b c d : Path p q) :
    D (replacementArcClass a c) = D (replacementArcClass a b) * D (replacementArcClass b c) ∧
    D (replacementArcClass b d) = D (replacementArcClass b c) * D (replacementArcClass c d) ∧
    D (replacementArcClass a d) =
      D (replacementArcClass a b) * D (replacementArcClass b c) * D (replacementArcClass c d) := by
  refine ⟨?_,?_,?_⟩
  · rw [←map_mul,replacementArcClass_mul]
  · rw [←map_mul,replacementArcClass_mul]
  · rw [←map_mul,←map_mul,replacementArcClass_mul,replacementArcClass_mul]

#print axioms replacement_arc_words

end WP.V5.BoundaryRelabelProposal
