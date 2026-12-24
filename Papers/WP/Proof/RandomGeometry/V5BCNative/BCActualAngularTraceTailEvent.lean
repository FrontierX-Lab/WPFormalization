import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualAngularLeafTailEvent

/-! The same angular tail controls all actual edge labels inside a retained
patch, including the labels at internal contour visits. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.CyclicReroot

open Common HeadBlob VertexRoot
open WP.V5.Brownian.BC.Geometry

/-- Any surviving finite angular trace with a large signed increment has
a true small-angle vertex at a short address of the original patch. -/
theorem angularTrace_large_smallAngle (c : Code) (s : Shape) (x : Coordinates s)
    (a : List Bool) (θ u L L' : ℝ) (z : TraceState)
    (hx : StrictAdmissible θ s x) (hu : 0 ≤ u)
    (hTrace : traceFrom c (.finite (decode s x), L) a = some (z, L'))
    (h : (s.numNodes : ℝ) * u < |L' - L|) :
    ∃ p : List Bool, p.length < s.numNodes ∧
      x ∈ angularAddressCell (originalSmallAngleRoot ((Real.pi / 2) * Real.exp (-u / 2))) s p := by
  induction s generalizing a θ L with
  | nil =>
    cases a with
    | nil =>
      have hL : L = L' := congrArg Prod.snd (Option.some.inj hTrace)
      rw [hL,sub_self,abs_zero] at h
      exact ((not_lt_of_ge (mul_nonneg (by positivity) hu)) h).elim
    | cons b a =>
      simp only [decode, traceFrom, List.foldl_cons, nextState, Option.bind_some,
        Option.map_none] at hTrace
      rw [List.foldl_fixed' (a := (none : Option (TraceState × ℝ))) (fun _ => rfl)] at hTrace
      cases hTrace
  | node w l r hl hr =>
    cases w
    cases a with
    | nil =>
      have hL : L = L' := congrArg Prod.snd (Option.some.inj hTrace)
      rw [hL,sub_self,abs_zero] at h
      exact ((not_lt_of_ge (mul_nonneg (by positivity) hu)) h).elim
    | cons b a =>
      let p := firstAngles l r x
      let xL := leftCoordinates l r x
      let xR := rightCoordinates l r x
      let ε := (Real.pi / 2) * Real.exp (-u / 2)
      obtain ⟨_,_,hL,hR,_,hSum,hStrictL,hStrictR⟩ := hx
      have hLocal (d : ℝ) (N M : ℕ) (hNM : N + M + 1 = (.node () l r : Shape).numNodes)
          (hd : |d| ≤ u) : (N : ℝ) * u < |L' - (L + d)| := by
        have htri := abs_add_le d (L' - (L + d))
        rw [show d + (L' - (L + d)) = L' - L by ring] at htri
        have hM : 0 ≤ (M : ℝ) * u := by positivity
        have hn : ((.node () l r : Shape).numNodes : ℝ) = (N : ℝ) + M + 1 := by
          exact_mod_cast hNM.symm
        rw [hn] at h
        nlinarith
      cases b
      · let d := leftLabelIncrement p.1 p.2
        by_cases hLarge : u < |d|
        · refine ⟨[],by simp [BinaryTree.numNodes],?_⟩
          rw [angularAddressCell_nil]
          change p.1 ≤ ε ∨ p.2 ≤ ε ∨ Real.pi - (p.1 + p.2) ≤ ε
          exact angularLabelIncrement_abs_large_cubic false p.1 p.2 u hL hR hSum hLarge
        · have hTrace' : traceFrom c (.finite (decode l xL),L + d) a = some (z,L') := hTrace
          obtain ⟨q,hq,hSmall⟩ := hl xL a p.1 (L + d) hStrictL hTrace'
            (hLocal d l.numNodes r.numNodes rfl (le_of_not_gt hLarge))
          refine ⟨false :: q,?_ ,hSmall⟩
          simp only [List.length_cons,BinaryTree.numNodes]
          omega
      · let d := rightLabelIncrement p.1 p.2
        by_cases hLarge : u < |d|
        · refine ⟨[],by simp [BinaryTree.numNodes],?_⟩
          rw [angularAddressCell_nil]
          change p.1 ≤ ε ∨ p.2 ≤ ε ∨ Real.pi - (p.1 + p.2) ≤ ε
          exact angularLabelIncrement_abs_large_cubic true p.1 p.2 u hL hR hSum hLarge
        · have hTrace' : traceFrom c (.finite (decode r xR),L + d) a = some (z,L') := hTrace
          have hNodes : r.numNodes + l.numNodes + 1 = (.node () l r : Shape).numNodes := by
            simp [BinaryTree.numNodes,Nat.add_comm r.numNodes l.numNodes]
          obtain ⟨q,hq,hSmall⟩ := hr xR a p.2 (L + d) hStrictR hTrace'
            (hLocal d r.numNodes l.numNodes hNodes (le_of_not_gt hLarge))
          refine ⟨true :: q,?_ ,hSmall⟩
          simp only [List.length_cons,BinaryTree.numNodes]
          omega

end WP.V5.Brownian.BC.CyclicReroot
