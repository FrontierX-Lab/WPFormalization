import Papers.WP.Proof.AlgebraicGeometry.ActualComplexOrbitNeighbourhoods

/-! Transfer ultrafilter convergence along a sequence over each point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}

variable {I : Type}

def refineSequence (l : Ultrafilter I) : Filter (I × ℕ) :=
  (l : Filter I).bind fun i => map (Prod.mk i) atTop

theorem eventual_sequence {l : Ultrafilter I} {p : I × ℕ → Prop} :
    (∀ᶠ z in refineSequence l, p z) ↔ ∀ᶠ i in (l : Filter I), ∀ᶠ j in atTop, p (i, j) := by
  simp only [refineSequence, eventually_bind, eventually_map]

instance sequence_neBot (l : Ultrafilter I) : (refineSequence l).NeBot := by
  rw [neBot_iff]
  intro he
  have h : ∀ᶠ _ in refineSequence l, False := by rw [he]; simp
  obtain ⟨i, hi⟩ := (eventual_sequence.mp h).exists
  exact hi.exists.choose_spec

theorem limit_of_approximation (R : P.Pairs) (l : Ultrafilter I)
    (a : I → P.Orbits) (b : I × ℕ → P.Orbits)
    (h : ∀ i, Tendsto (fun j => b (i, j)) atTop (𝓝 (a i))) (z : P.Orbits)
    (hz : Tendsto b (Ultrafilter.of (refineSequence l) : Filter (I × ℕ)) (𝓝 z)) :
    Tendsto a (l : Filter I) (𝓝 z) := by
  refine tendsto_def.mpr fun W hw => ?_
  obtain ⟨B, hB, hc, hs⟩ := closed_neighbourhood R z W hw
  by_contra hn
  have h₁ : ∀ᶠ i in (l : Filter I), a i ∉ W := Ultrafilter.compl_mem_iff_notMem.mpr hn
  have h₂ : ∀ᶠ y in refineSequence l, b y ∉ B := by
    apply eventual_sequence.mpr
    filter_upwards [h₁] with i hi
    exact (h i).eventually (hc.isOpen_compl.mem_nhds (mt (@hs _) hi))
  obtain ⟨x, h₃, h₄⟩ := ((hz.eventually hB).and
    (h₂.filter_mono (Ultrafilter.of_le _))).exists
  exact h₄ h₃

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
