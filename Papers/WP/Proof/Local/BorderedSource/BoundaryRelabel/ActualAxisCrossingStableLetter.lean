import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffTreeReadout

/-! The deck element of a genuine once-crossing axis is the literal stable
letter of the original single-cuff HNN sides. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MulAction
open scoped UpperHalfPlane MatrixGroups Pointwise Topology

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN

/-- If an original deck element carries one actual point of the first
chamber into the second, it carries that entire chamber into its partner
and is an admissible literal stable letter. -/
theorem actual_nonsplitting_sides_with_crossing_deck
    {Γ : SurfaceGroup} {a : PSLAxis Γ} (D : CutSides a)
    (d : Deck Γ) (x : ℍ) (hx : x ∈ FN.componentRegion a D.left)
    (hd : (d : PSL2) • x ∈ FN.componentRegion a D.right) :
    ∃ S : NonseparatingSides D, S.stableLetter = d := by
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  let H := actualSingleCutComponentEquiv Γ a
  let A := H D.left
  let B := H D.right
  have hA : CutTree.componentRegion Γ cut A = FN.componentRegion a D.left :=
    actualSingleCutComponentEquiv_region Γ a D.left
  have hB : CutTree.componentRegion Γ cut B = FN.componentRegion a D.right :=
    actualSingleCutComponentEquiv_region Γ a D.right
  have hxA : x ∈ CutTree.componentRegion Γ cut A := hA.symm ▸ hx
  have hdB : (d : PSL2) • x ∈ CutTree.componentRegion Γ cut B := hB.symm ▸ hd
  have hdA : (d : PSL2) • x ∈ CutTree.componentRegion Γ cut (d • A) := by
    change (d : PSL2) • x ∈ CutTree.componentRegion Γ cut (CutTree.componentAction Γ cut d A)
    rw [CutTree.componentRegion_move]
    exact mem_image_of_mem _ hxA
  have hMove : d • A = B := hdA.2.symm.trans hdB.2
  have hSide : (fun z : ℍ => (d : PSL2) • z) '' FN.componentRegion a D.left =
      FN.componentRegion a D.right := by
    rw [← hA, ← hB, ← CutTree.componentRegion_move]
    exact congrArg (CutTree.componentRegion Γ cut) hMove
  refine ⟨⟨d, hSide, fun e => ?_⟩, rfl⟩
  have hStabA := actualSingleCutComponentEquiv_stabilizer Γ a D.left
  have hStabB := actualSingleCutComponentEquiv_stabilizer Γ a D.right
  have he₀ : e.val ∈ stabilizer (Deck Γ) B := hStabB.symm ▸ D.edgeRight e.property
  have he : e.val • B = B := he₀
  have hk : d⁻¹ * e.val * d ∈ stabilizer (Deck Γ) A := by
    change (d⁻¹ * e.val * d) • A = A
    rw [mul_smul, mul_smul, hMove, he, ← hMove, inv_smul_smul]
  exact hStabA ▸ hk

/-- A connected part of a true geodesic which stays in the actual cut
complement remains in its original chamber in either traversal direction. -/
theorem actual_axis_interval_remains_in_cut_component
    {Γ : SurfaceGroup} {a : PSLAxis Γ} (b : PSLAxis Γ) (c : FN.CutComponent a)
    (s t : ℝ) (hs : b.axis s ∈ FN.componentRegion a c)
    (hArc : ∀ r ∈ uIcc s t, b.axis r ∈ FN.cutComplement a) :
    b.axis t ∈ FN.componentRegion a c := by
  let e : uIcc s t → FN.CutPoint a := fun r => ⟨b.axis r.val, hArc r.val r.property⟩
  have he : Continuous e := (b.isometry.continuous.comp continuous_subtype_val).subtype_mk _
  let first : uIcc s t := ⟨s, left_mem_uIcc⟩
  let last : uIcc s t := ⟨t, right_mem_uIcc⟩
  have hConn : IsPreconnected (range e) := by
    let : PreconnectedSpace (uIcc s t) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    exact isPreconnected_range he
  have hE : ConnectedComponents.mk (e last) = ConnectedComponents.mk (e first) := by
    have hSub := hConn.subset_connectedComponent (mem_range_self first)
    exact (ConnectedComponents.coe_eq_coe).mpr
      ((connectedComponent_eq_iff_mem).mpr (hSub (mem_range_self last)))
  obtain ⟨r, hr, hr'⟩ := hs
  have hEq : r = e first := Subtype.ext hr'
  exact ⟨e last, hE.trans (congrArg ConnectedComponents.mk hEq ▸ hr), rfl⟩

/-- An oriented once-crossing period supplies the literal stable letter.
The part from just after the wall crossing to the end of the period stays
in the physical cut complement. -/
theorem actual_single_crossing_axis_selects_stable_letter
    {Γ : SurfaceGroup} {a : PSLAxis Γ} (D : CutSides a) (b : PSLAxis Γ)
    (s t : ℝ) (hst : t ≤ s + b.period)
    (hs : b.axis s ∈ FN.componentRegion a D.left)
    (ht : b.axis t ∈ FN.componentRegion a D.right)
    (hTail : ∀ r ∈ Icc t (s + b.period), b.axis r ∈ FN.cutComplement a) :
    ∃ S : NonseparatingSides D, S.stableLetter = b.deck := by
  have hR := actual_axis_interval_remains_in_cut_component b D.right t (s + b.period) ht
    (by rw [uIcc_of_le hst]; exact hTail)
  exact actual_nonsplitting_sides_with_crossing_deck D b.deck (b.axis s) hs
    (b.translates s ▸ hR)

end WP.V5.Local.BorderedSource
