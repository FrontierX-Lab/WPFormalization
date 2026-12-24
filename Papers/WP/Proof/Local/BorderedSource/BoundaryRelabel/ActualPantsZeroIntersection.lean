import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsCurveCrossings

/-! When the distinct original cuffs of two full pants systems have
no intersection, both systems give the same original geodesic traces. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}

/-- If every distinct pair of original cuffs is disjoint, the two full
reference systems agree up to permutation of their actual geodesic traces. -/
theorem actual_pants_reference_permutation_of_disjoint_distinct_traces
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C D : ReferencePants R P g)
    (hApart : ∀ i j, curveTrace (D.axis i) ≠ curveTrace (C.axis j) →
      Disjoint (curveTrace (D.axis i)) (curveTrace (C.axis j))) :
    ∃ e : Equiv.Perm (Fin (pantsDimension g n)), ∀ j,
      curveTrace (D.axis j) = curveTrace (C.axis (e j)) := by
  have hOne (i : Fin (pantsDimension g n)) :
      ∃ j, curveTrace (D.axis i) = curveTrace (C.axis j) := by
    by_contra! h
    have hC := actual_pants_cuff_intersection_or_member l C (D.axis i) (D.simple i)
    rcases hC with hMem | ⟨j,p,h₀,h₁⟩
    · obtain ⟨j,hj⟩ := hMem
      exact h j hj
    · exact Set.disjoint_left.mp (hApart i j (h j)) h₀ h₁
  choose e he using hOne
  have hE : Function.Injective e := by
    intro i j hij
    by_contra hne
    have heq : curveTrace (D.axis i) = curveTrace (D.axis j) := by
      rw [he i,he j,hij]
    let p := projection R.val ((D.axis i).axis 0)
    have h₀ : p ∈ curveTrace (D.axis i) := mem_image_of_mem _ (mem_range_self 0)
    exact Set.disjoint_left.mp (D.disjoint i j hne) h₀ (heq ▸ h₀)
  exact ⟨Equiv.ofBijective e ⟨hE,Finite.injective_iff_surjective.mp hE⟩,he⟩

end WP.V5.BoundaryRelabelProposal
