import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualReturningCornerWalk

/-! The two labelled boundary walks have their prescribed orientations. -/

noncomputable section
set_option autoImplicit false
open Set Function unitInterval
open scoped unitInterval
namespace WP.V5.GenuineChildCut.TightReturn
open WP.V5.Stage1.LeafNeighborhood
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.GeodesicNeighborhood

open _root_.Classical in
theorem named
    {X : Type} [MetricSpace X] (U A : ℝ → X) (hU : Continuous U) (hA : Continuous A)
    (L b ell : ℝ) (hStart : A 0 = U 0) (hEnd : A ell = U b) (hPeriod : U L = U 0)
    (N : EmbeddedNetwork.{0, 0} X) (D : NeighborhoodData N)
    (M : RecordedThreeEdges N ![0, b, 0] ![b, L, ell] ![U, U, A])
    (c : D.rotation.BoundaryCycle N) (i : Fin 3) (hi : i ≠ 0)
    (hC : D.rotation.cycleDarts N c =
      {(M.index.prodCongr (Equiv.refl Bool)) (returningSameShoreBoundaryDarts (i,false)),
       (M.index.prodCongr (Equiv.refl Bool)) (returningSameShoreBoundaryDarts (i,true))}) :
    let P := affinePhasePath A hA 0 ell
    let W := NeighborhoodData.frontierLoop N D
      (cycleClosedLoop N D.rotation WP.Topology.FiniteCyclicInterval.classics c)
    (i = 1 ∧ W.FreelyHomotopic
      (twoArmClosedLoop P ((affinePhasePath U hU b 0).cast hEnd hStart))) ∨
    (i = 2 ∧ W.FreelyHomotopic
      (twoArmClosedLoop P ((affinePhasePath U hU b L).cast hEnd
        (hStart.trans hPeriod.symm))).reverse) := by
  classical
  intro P W
  have hDart (j : Fin 3) (r : I) :
      dartPoint N ((M.index j,false),r) =
        (![U, U, A] : Fin 3 → ℝ → X) j
          ((![0, b, 0] : Fin 3 → ℝ) j + r.val *
            ((![b, L, ell] : Fin 3 → ℝ) j-(![0, b, 0] : Fin 3 → ℝ) j)) := by
    change N.curve (M.index j)
      ((1-r.val)*N.start (M.index j)+r.val*N.finish (M.index j)) = _
    have hCurve : N.curve (M.index j) = (![U, U, A] : Fin 3 → ℝ → X) j := congrFun M.curve_eq j
    have hStart' : N.start (M.index j) = (![0, b, 0] : Fin 3 → ℝ) j := congrFun M.start_eq j
    have hFinish : N.finish (M.index j) = (![b, L, ell] : Fin 3 → ℝ) j := congrFun M.finish_eq j
    rw [hCurve,hStart',hFinish]
    apply congrArg ((![U, U, A] : Fin 3 → ℝ → X) j)
    ring
  have hDartInv (j : Fin 3) (r : I) :
      dartPoint N ((M.index j,true),r) =
        (![U, U, A] : Fin 3 → ℝ → X) j
          ((![b, L, ell] : Fin 3 → ℝ) j + r.val *
            ((![0, b, 0] : Fin 3 → ℝ) j-(![b, L, ell] : Fin 3 → ℝ) j)) := by
    change N.curve (M.index j)
      ((1-r.val)*N.finish (M.index j)+r.val*N.start (M.index j)) = _
    have hCurve : N.curve (M.index j) = (![U, U, A] : Fin 3 → ℝ → X) j := congrFun M.curve_eq j
    have hStart' : N.start (M.index j) = (![0, b, 0] : Fin 3 → ℝ) j := congrFun M.start_eq j
    have hFinish : N.finish (M.index j) = (![b, L, ell] : Fin 3 → ℝ) j := congrFun M.finish_eq j
    rw [hCurve,hStart',hFinish]
    apply congrArg ((![U, U, A] : Fin 3 → ℝ → X) j)
    ring
  have h12 : i = 1 ∨ i = 2 := by
    fin_cases i <;> simp_all
  rcases h12 with h | h
  · subst i
    let Q := (affinePhasePath U hU b 0).cast hEnd hStart
    have hCycle : D.rotation.cycleDarts N c = {(M.index 2,false),(M.index 0,true)} := by
      rw [hC]
      exact @Finset.pair_comm _ (Classical.decEq _) _ _
    exact Or.inl ⟨rfl,actual_two_named_dart_frontier_freelyHomotopic_two_arms
      N D c (M.index 2,false) (M.index 0,true)
      (fun he => Bool.false_ne_true (congrArg Prod.snd he)) hCycle P Q
      (hDart 2) (hDartInv 0)⟩
  · subst i
    let Q := (affinePhasePath U hU b L).cast hEnd (hStart.trans hPeriod.symm)
    have hCycle : D.rotation.cycleDarts N c = {(M.index 1,true),(M.index 2,true)} := hC
    have hInvP (r : I) : dartPoint N ((M.index 2,true),r) = P.symm r := by
      rw [hDartInv 2 r]
      change A (ell+r.val*(0-ell)) = A (0+(1-r.val)*(ell-0))
      congr 1
      ring
    have hInvQ (r : I) : dartPoint N ((M.index 1,true),r) = Q.symm r := by
      rw [hDartInv 1 r]
      change U (L+r.val*(b-L)) = U (b+(1-r.val)*(L-b))
      congr 1
      ring
    have hFront := actual_two_named_dart_frontier_freelyHomotopic_two_arms
      N D c (M.index 1,true) (M.index 2,true)
      (fun he => (by decide : (1 : Fin 3) ≠ 2) (M.index.injective (congrArg Prod.fst he))) hCycle
      Q.symm P.symm hInvQ hInvP
    rw [← two_arm_closed_loop_reverse P Q] at hFront
    exact Or.inr ⟨rfl,hFront⟩

end WP.V5.GenuineChildCut.TightReturn
end
