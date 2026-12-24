import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafClippedAxes
import Papers.WP.Proof.External.ShortLoopStraighteningGeometry

/-! Two arcs that only meet at their paired endpoints concatenate to an
actual simple closed loop of the original finite quotient. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane unitInterval Topology

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP.External.ShortLoopStraighteningGeometry

private theorem bc_two_arcs_joined_injective {X : Type*} [TopologicalSpace X] {x y : X}
    (F G : Path x y) (hF : Function.Injective F) (hG : Function.Injective G)
    (hMeet : ∀ s t : unitInterval, F s = G t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    InjOn (F.trans G.symm) (Ico (0 : unitInterval) 1) := by
  intro s hs t ht he
  rw [Path.trans_apply,Path.trans_apply] at he
  split_ifs at he with hS hT
  · have h := congrArg Subtype.val (hF he)
    exact Subtype.ext (by dsimp only at h; linarith)
  · rw [Path.symm_apply] at he
    rcases hMeet _ _ he with ⟨_,h⟩ | ⟨_,h⟩
    · have ht' : (t : ℝ) < 1 := ht.2
      have h' := congrArg Subtype.val h
      change 1 - (2 * (t : ℝ) - 1) = 0 at h'
      exfalso
      linarith
    · have ht' : (1 : ℝ) / 2 < t := lt_of_not_ge hT
      have h' := congrArg Subtype.val h
      change 1 - (2 * (t : ℝ) - 1) = 1 at h'
      exfalso
      linarith
  · rw [Path.symm_apply] at he
    rcases hMeet _ _ he.symm with ⟨_,h⟩ | ⟨_,h⟩
    · have hs' : (s : ℝ) < 1 := hs.2
      have h' := congrArg Subtype.val h
      change 1 - (2 * (s : ℝ) - 1) = 0 at h'
      exfalso
      linarith
    · have hs' : (1 : ℝ) / 2 < s := lt_of_not_ge hS
      have h' := congrArg Subtype.val h
      change 1 - (2 * (s : ℝ) - 1) = 1 at h'
      exfalso
      linarith
  · have h := congrArg Subtype.val (hG (by
       simpa only [Path.symm_apply,Function.comp_apply] using he))
    change 1 - (2 * (s : ℝ) - 1) = 1 - (2 * (t : ℝ) - 1) at h
    exact Subtype.ext (by linarith)

/-- Joining the proposed two paths closes exactly at their common
endpoints, and the actual loop is simple. -/
theorem bc_two_arcs_form_simple_closed_loop {X : Type*} [TopologicalSpace X] {x y : X}
    (F G : Path x y) (hF : Function.Injective F) (hG : Function.Injective G)
    (hMeet : ∀ s t : unitInterval, F s = G t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    ∃ L : ClosedLoop X, L.map = (F.trans G.symm).toContinuousMap ∧ L.Simple := by
  let P := F.trans G.symm
  let L : ClosedLoop X := ⟨P.toContinuousMap, P.source.trans P.target.symm⟩
  exact ⟨L,rfl,bc_two_arcs_joined_injective F G hF hG hMeet⟩

end WP.V5.Brownian.BC.FiniteForestGeometry
