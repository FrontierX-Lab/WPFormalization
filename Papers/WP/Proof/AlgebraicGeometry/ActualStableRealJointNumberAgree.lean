import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberLifted
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCusp
import Papers.WP.Proof.Intersection.Uniqueness

/-! Uniqueness on all labelled types and passage to every nonnegative face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical

open Finset

open Leading MeasureTheory WP.V5.GenuineChildCut

theorem low_agree {g : ℕ} (hg : g ≤ 1) (L : List ℝ) (hs : WP.Stable g L.length) :
    paired g L = Cutting.paired g L :=
  (low_value standard hg hs L.get).symm

theorem agree_law (h : Law paired) (m : ℕ) : Agree observed paired m := by
  refine law_unique observed_law h ?_ ?_ m
  · intro L hl hp
    rw [low_agree (by decide : 0 ≤ 1) L (by unfold WP.Stable; omega)]
    exact three_agree L hl hp
  intro x hx
  rw [low_agree le_rfl [x] (by unfold WP.Stable; simp)]
  exact torus_pairing x hx

theorem positive (h : Law paired) {g n : ℕ} (hn : 0 < n) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hp : ∀ i, 0 < L i) :
    (actualWPModuliMeasure g n L Set.univ).toReal = WP.boundaryVolumeModel standard g n L := by
  have hl : 0 < (List.ofFn L).length := by simpa using hn
  have hs' : WP.Stable g (List.ofFn L).length := by simpa using hs
  have hp' : ∀ x ∈ List.ofFn L, 0 < x := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact hp j
  have hm := agree_law h _ g _ (Nat.lt_succ_self _) (List.length_pos_iff.mp hl) hs' hp'
  unfold observed paired at hm
  rw [volumeAt_ofFn g L hs] at hm
  refine hm.trans ?_
  generalize he : List.ofFn L = M
  have hlen : n = M.length := by rw [← he,List.length_ofFn]
  subst n
  have hget : M.get = L := List.ofFn_injective ((List.ofFn_get M).trans he.symm)
  rw [hget]

theorem all_faces (h : Law paired) (P : WP.PsiTheory)
    {g n : ℕ} (hn : 0 < n) (hs : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure g n L Set.univ).toReal = WP.boundaryVolumeModel P g n L := by
  rw [WP.PsiTheory.eq_of_unique P standard]
  exact Physical.Face.volume_extend hs hL (WP.boundaryVolumeModel standard g n)
    (by unfold WP.boundaryVolumeModel; fun_prop) (positive h hn hs)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical
