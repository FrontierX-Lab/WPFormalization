import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopPairing

/-! The self-node pairing counts the two orders of the preimages of the node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

open ComplexEtale ComplexEtale.Pieces StableReal.Joint StableReal.Joint.Descendant
variable {g : ℕ}

def unordered (g : ℕ) (L : List ℤ) : ℝ := by
  let d := 0 :: 0 :: L
  let h : 2 < 2 * (g - 1) + (d.length + 2) := by simp [d]; omega
  let _ := actual_compact h
  exact pairing h (compactCover (comparisons h))
    (retained h (fun i => (d.get i).toNat)) / 2

theorem unordered_eq (g : ℕ) (L : List ℤ) (hL : ∀ a ∈ L, 0 ≤ a) :
    unordered g L = geometricPsi (g - 1) (List.replicate 4 0 ++ L) / 2 := by
  have hd (a : ℤ) (ha : a ∈ 0 :: 0 :: L) : 0 ≤ a := by
    rcases List.mem_cons.mp ha with rfl|h
    · exact le_rfl
    rcases List.mem_cons.mp h with rfl|h'
    · exact le_rfl
    exact hL _ h'
  unfold unordered
  exact congrArg (· / 2) (retained_value (g := g - 1) (0 :: 0 :: L) _ _ hd)

theorem boundary_eq (g : ℕ) (L : List ℤ) (h : 0 < L.length) (hL : ∀ a ∈ L, 0 ≤ a) :
    boundary geometricPsi g L = unordered g L / 6 + Separating.oriented g L := by
  rw [Separating.boundary_eq g L h hL,unordered_eq g L hL]
  ring

def cotangentTest (g : ℕ) (L : List ℤ) (hg : 2 ≤ g) : ℝ := by
  let d := 1 :: 0 :: L
  let r : 2 < 2 * g + d.length := by omega
  exact actualIntegral r (@markedProduct _ (Carrier r) (ring r)
    (StableReal.Joint.marked r) (fun i => (d.get i).toNat))

theorem cotangentTest_eq (g : ℕ) (L : List ℤ) (hg : 2 ≤ g) (hL : ∀ a ∈ L, 0 ≤ a) :
    cotangentTest g L hg = geometricPsi g (1 :: 0 :: L) := by
  have hd (a : ℤ) (ha : a ∈ 1 :: 0 :: L) : 0 ≤ a := by
    rcases List.mem_cons.mp ha with rfl|h
    · decide
    rcases List.mem_cons.mp h with rfl|h'
    · exact le_rfl
    exact hL _ h'
  rw [geometricPsi_eq g (1 :: 0 :: L) (by unfold WP.Stable; omega) hd,actual_pure]
  rfl

theorem sorted (H : ∀ (g : ℕ) (m : ℤ) (d : List ℤ) (hg : 2 ≤ g),
    2 ≤ m → (∀ i ∈ d, 2 ≤ i ∧ i ≤ m) →
    (m :: d).sum = 3 * (g : ℤ) - 3 + (m :: d).length →
    let L := (m + 1) :: d
    cotangentTest g L hg = Separating.oriented g L + unordered g L / 6) : SortedDVV := by
  apply Separating.sorted
  intro g m d hg hm hd he
  have hl (a : ℤ) (ha : a ∈ (m + 1) :: d) : 0 ≤ a := by
    rcases List.mem_cons.mp ha with rfl|h
    · omega
    exact le_trans (by decide) (hd a h).1
  have h := H g m d hg hm hd he
  dsimp only at h ⊢
  rw [cotangentTest_eq _ _ hg hl,unordered_eq _ _ hl] at h
  linarith

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
