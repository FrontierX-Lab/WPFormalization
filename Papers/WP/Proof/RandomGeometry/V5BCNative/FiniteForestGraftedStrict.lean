import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedTrace
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.FreeIff
import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.RedIncoming

/-! Strict angle cells with the original incoming type at every
slot of a finite forest. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot OrdinaryOffspring CyclicReroot
open WP.V5.Brownian.BC.Geometry

theorem strict_of_incoming_le {θ η : ℝ} (s : Shape) (x : Coordinates s)
    (hθ : 0 ≤ θ) (hθη : θ ≤ η) (h : StrictAdmissible η s x) :
    StrictAdmissible θ s x := by
  obtain ⟨_, hη, hFree, hSum⟩ := (strict_root_iff s η x).mp h
  exact (strict_root_iff s θ x).mpr
    ⟨hθ, hθη.trans_lt hη, hFree, (add_le_add hθη le_rfl).trans_lt hSum⟩

theorem strictAdmissible_graft (θ : ℝ) (s : Shape) (x : Coordinates s)
    (t : LeafNodeIndex s → Shape) (y : ∀ i, Coordinates (t i))
    (hx : StrictAdmissible θ s x)
    (hy : ∀ i, StrictAdmissible (graftLeafIncoming θ s x i) (t i) (y i)) :
    StrictAdmissible θ (graftLeafShapes s t) ((splitGraftedLeaves s t).symm (x,y)) := by
  induction s generalizing θ with
  | nil => exact hy ()
  | node u l r hl hr =>
    cases u
    let tl : LeafNodeIndex l → Shape := fun i => t (.inl i)
    let tr : LeafNodeIndex r → Shape := fun i => t (.inr i)
    let a := graftLeafShapes l tl
    let b := graftLeafShapes r tr
    let ab := firstAngles l r x
    let zl := (splitGraftedLeaves l tl).symm (leftCoordinates l r x,fun i => y (.inl i))
    let zr := (splitGraftedLeaves r tr).symm (rightCoordinates l r x,fun i => y (.inr i))
    change StrictAdmissible θ (.node () a b) ((WP.V5.BC.splitBranch a b).symm (ab,zl,zr))
    rw [StrictAdmissible,packed_first,packed_left,packed_right]
    obtain ⟨h0,hπ,ha,hb,hθ,hS,hL,hR⟩ := hx
    exact ⟨h0,hπ,ha,hb,hθ,hS,
      hl ab.1 (leftCoordinates l r x) tl (fun i => y (.inl i)) hL (fun i => hy (.inl i)),
      hr ab.2 (rightCoordinates l r x) tr (fun i => y (.inr i)) hR (fun i => hy (.inr i))⟩

private theorem graftLeafIncoming_half_of_cubic_sums (θ : ℝ) (s : Shape) (x : Coordinates s)
    (hθ : θ ≤ Real.pi / 2) (hx : StrictAdmissible θ s x)
    (hS : ∀ z : CubicIndex s, (cubicAngles s x z).1 + (cubicAngles s x z).2 < Real.pi / 2)
    (i : LeafNodeIndex s) : graftLeafIncoming θ s x i ≤ Real.pi / 2 := by
  induction s generalizing θ with
  | nil => exact hθ
  | node u l r hl hr =>
    cases u
    obtain ⟨_,_,ha,hb,_,_,hL,hR⟩ := hx
    have h := hS (.inl ())
    change (firstAngles l r x).1 + (firstAngles l r x).2 < Real.pi / 2 at h
    cases i with
    | inl i =>
      exact hl (firstAngles l r x).1 (leftCoordinates l r x) (by linarith) hL
        (fun z => hS (.inr (.inl z))) i
    | inr i =>
      exact hr (firstAngles l r x).2 (rightCoordinates l r x) (by linarith) hR
        (fun z => hS (.inr (.inr z))) i

/-- On an actual red incoming patch every other leaf attaches at its
original type in the nonobtuse range. The nil patch is included. -/
theorem redIncoming_graftLeafIncoming_le_half (s : Shape) (x : Coordinates s)
    (h : BlobPatchCell (redIncomingPatch s) x) (i : LeafNodeIndex s) :
    graftLeafIncoming 0 s x i ≤ Real.pi / 2 := by
  have hx : StrictAdmissible 0 s x := by
    simpa [patchIncomingType,RootPortRed,redIncomingPatch] using h.1
  exact graftLeafIncoming_half_of_cubic_sums 0 s x (by linarith [Real.pi_pos]) hx
    (redIncoming_blobCell_half s x h) i

/-- Splice the actual two open halves of an incoming cut; both strict
half-angle hypotheses give strict admissibility at the new physical root. -/
theorem strictAdmissible_swing_half (s a : Shape) (x : Coordinates s) (y : Coordinates a)
    (hx : StrictAdmissible (Real.pi / 2) s x) (hy : StrictAdmissible (Real.pi / 2) a y) :
    StrictAdmissible 0 (swingLeft s a) (swingCoordinates s a (x,y)) := by
  have hS := strict_root_sum s (Real.pi / 2) x hx
  have hA := strict_root_sum a (Real.pi / 2) y hy
  exact (swingCoordinates_free_iff s a x y).mpr
    ⟨strict_free s _ _ hx, strict_free a _ _ hy, by linarith⟩

end WP.V5.Brownian.BC.FiniteForestCoding
