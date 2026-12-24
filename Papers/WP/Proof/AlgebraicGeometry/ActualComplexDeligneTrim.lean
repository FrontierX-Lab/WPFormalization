import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFiniteMasses

/-! Smooth invariant removal of a closed set with a prescribed open neighbourhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

open Filter
open scoped _root_.Topology ContDiff
variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}

theorem trim [CompactSpace P.Orbits] (R : P.Pairs) {K U : Set P.Orbits}
    (hk : IsClosed K) (hu : IsOpen U) (hku : K ⊆ U) :
    ∃ ρ : Index Y → Model d → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (ρ i) (P i).coordinates.domain) ∧
      (∀ i j x y, x ∈ (P i).coordinates.domain → y ∈ (P j).coordinates.domain →
        (P.curve i x ⟶ P.curve j y) → ρ i x = ρ j y) ∧
      (∀ i x (hx : x ∈ (P i).coordinates.domain), P.orbit ⟨i, x, hx⟩ ∉ U → ρ i x = 1) ∧
      ∀ i x (hx : x ∈ (P i).coordinates.domain), P.orbit ⟨i, x, hx⟩ ∈ K →
        ∀ᶠ y in 𝓝 x, ρ i y = 0 := by
  classical
  let O (v : P.Orbits) := if v ∈ K then U else Kᶜ
  have ho (v : P.Orbits) : O v ∈ 𝓝 v := by
    unfold O
    split
    · exact hu.mem_nhds (hku ‹_›)
    · exact hk.isOpen_compl.mem_nhds ‹_›
  obtain ⟨N,T,f,L,hc,hs,hm⟩ := finite_masses_in R O ho
  let s := Finset.univ.filter fun r => f r ∉ K
  refine ⟨fun i x => ∑ r ∈ s, mass R (T.normalized R r) i x,?_,?_,?_,?_⟩
  · exact fun i => ContDiffOn.sum fun r _ => mass_smooth R _ i
  · exact fun i j x y hx hy a => Finset.sum_congr rfl fun r _ => mass_invariant R _ hx hy a
  · intro i x hx hn
    rw [← T.partition R hx]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r hr h
    by_contra he
    have ht := hs r (hm r i x hx he)
    have h₀ : f r ∈ K := Classical.byContradiction fun h₀ => h (Finset.mem_filter.mpr ⟨hr,h₀⟩)
    rw [show O (f r) = U by simp [O,h₀]] at ht
    exact hn ht
  intro i x hx ht
  have h (r : Fin N) : ∀ᶠ y in 𝓝 x, r ∈ s → mass R (T.normalized R r) i y = 0 := by
    by_cases hr : r ∈ s
    · have hn : P.orbit ⟨i,x,hx⟩ ∉ L r := by
        intro hh
        have h' := hs r hh
        rw [show O (f r) = Kᶜ by simp [O,(Finset.mem_filter.mp hr).2]] at h'
        exact h' ht
      filter_upwards [orbit_eventually (hc r).isOpen_compl hx hn] with y hy _
      exact Classical.byContradiction fun he => hy.choose_spec (hm r i y hy.choose he)
    exact Eventually.of_forall fun _ hr' => (hr hr').elim
  filter_upwards [eventually_all.mpr h] with y hy
  exact Finset.sum_eq_zero hy

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
