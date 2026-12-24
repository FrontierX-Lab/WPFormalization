import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutUniqueness
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! The only positive base comparison left in addition to the compact recursion is the torus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting


theorem three_agree (L : List ℝ) (h : L.length = 3) (hp : ∀ t ∈ L, 0 < t) :
    observed 0 L = paired 0 L := by
  have ht (n : ℕ) (hn : n = 3) (l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i) :
      (actualWPModuliMeasure 0 n l Set.univ).toReal = boundaryValue 0 n l := by
    subst n
    have hs : WP.Stable 0 3 := by decide
    have hm := (volume_on_joint_atlas hs _ cohomologyData_atlas _ l
      (trinion_approximation l hl)).2
    rw [← map_actualWPStableModuliEquiv, Measure.map_apply
      (actualWPStableModuliEquiv 0 3 l hs hl).measurable MeasurableSet.univ,
      Set.preimage_univ] at hm
    exact hm
  unfold observed volumeAt paired
  rw [ite_eq_left (show 2 < 2 * 0 + L.length by omega)]
  exact ht _ h L.get (fun j => (hp _ (List.get_mem L j)).le)

def TorusPairing : Prop := ∀ x : ℝ, 0 < x → observed 1 [x] = paired 1 [x]

theorem positive_iff_agree :
    MassIdentity ↔ ∀ d, Agree observed paired d := by
  constructor
  · intro h _ g L _ hn hs hp
    unfold observed volumeAt paired
    rw [ite_eq_left (show 2 < 2 * g + L.length from hs)]
    exact h g _ (List.length_pos_iff.mpr hn) hs L.get (fun j => hp _ (List.get_mem L j))
  intro h g n hn hs L hp
  have hl : 0 < (List.ofFn L).length := by simpa using hn
  have hs' : WP.Stable g (List.ofFn L).length := by simpa using hs
  have hp' : ∀ x ∈ List.ofFn L, 0 < x := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact hp j
  have hm := h _ g _ (Nat.lt_succ_self _) (List.length_pos_iff.mp hl) hs' hp'
  unfold observed paired at hm
  rw [volumeAt_ofFn g L hs] at hm
  change _ = boundaryValue g n L
  refine hm.trans ?_
  generalize he : List.ofFn L = M
  have hlen : n = M.length := by rw [← he,List.length_ofFn]
  subst n
  have hget : M.get = L := List.ofFn_injective ((List.ofFn_get M).trans he.symm)
  rw [hget]

theorem positive_iff_cut :
    MassIdentity ↔ TorusPairing ∧ Law paired := by
  rw [positive_iff_agree]
  constructor
  · intro h
    exact ⟨fun x hx => h 2 1 [x] (show WP.complexity 1 1 < 2 by decide) (List.cons_ne_nil _ _)
      (show WP.Stable 1 1 by decide) (by simp [hx]),law_congr observed_law h⟩
  exact fun h => law_unique observed_law h.2 three_agree h.1

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
