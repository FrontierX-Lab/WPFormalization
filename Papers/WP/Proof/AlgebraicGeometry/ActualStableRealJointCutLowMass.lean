import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutBounded

/-! From a genus-bounded compact recursion to actual masses, including all zero faces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting

open Finset

open Leading

open MeasureTheory WP.V5.GenuineChildCut

theorem bounded_positive {G : ℕ} (h : BoundedLaw G paired)
    {g n : ℕ} (hg : g ≤ G) (hn : 0 < n) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hp : ∀ i, 0 < L i) :
    (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L := by
  have ht : BoundedLaw G observed := fun g x L _ => observed_law g x L
  have hl : 0 < (List.ofFn L).length := by simpa using hn
  have hs' : WP.Stable g (List.ofFn L).length := by simpa using hs
  have hp' : ∀ x ∈ List.ofFn L, 0 < x := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact hp j
  have hm := law_unique_bounded ht h three_agree torus_pairing _ g _ hg
    (Nat.lt_succ_self _) (List.length_pos_iff.mp hl) hs' hp'
  unfold observed paired at hm
  rw [volumeAt_ofFn g L hs] at hm
  refine hm.trans ?_
  generalize he : List.ofFn L = M
  have hlen : n = M.length := by rw [← he,List.length_ofFn]
  subst n
  have hget : M.get = L := List.ofFn_injective ((List.ofFn_get M).trans he.symm)
  rw [hget]

theorem bounded_mass {G : ℕ} (h : BoundedLaw G paired)
    {g n : ℕ} (hg : g ≤ G) (hn : 0 < n) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L := by
  exact Physical.Face.volume_extend hs hL (boundaryValue g n)
    (by unfold boundaryValue; fun_prop) (bounded_positive h hg hn hs)

theorem low_mass (h : ∀ g x (L : List ℝ), g ≤ 1 → 2 ≤ WP.complexity g (L.length + 1) →
    0 < x → (∀ t ∈ L, 0 < t) → paired g (x :: L) = step paired g x L)
    {g n : ℕ} (hg : g ≤ 1) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L :=
  bounded_mass (G := 1) h hg (by unfold WP.Stable at hs; omega) hs L hL

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting
