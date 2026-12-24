import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSubordinate

/-! Finite subordinate masses on the marked orbit quotient. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}
variable {i : Index Y} {x : Model d} (R : P.Pairs)

theorem finite_masses_in [CompactSpace P.Orbits]
    (O : P.Orbits → Set P.Orbits) (ho : ∀ z, O z ∈ 𝓝 z) :
    ∃ (N : ℕ) (U : P.FiniteCover N) (f : Fin N → P.Orbits) (K : Fin N → Set P.Orbits),
      (∀ r, IsClosed (K r)) ∧ (∀ r, K r ⊆ O (f r)) ∧
      ∀ r i x (hx : x ∈ (P i).coordinates.domain),
        mass R (FiniteCover.normalized R U r) i x ≠ 0 → P.orbit ⟨i, x, hx⟩ ∈ K r := by
  classical
  choose K hk hc hs using fun z => closed_neighbourhood R z (O z) (ho z)
  choose u hu ha using fun z => saturation_within z (K z) (hk z)
  have h : Set.univ ⊆ ⋃ z, (u z).saturation := fun z _ => Set.mem_iUnion.mpr ⟨z, hu z⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ (fun z => (u z).open_saturation R) h
  let e := Fintype.equivFin ↥t
  let f := fun r => (e.symm r).val
  have hcov : ∀ i x, x ∈ (P i).coordinates.domain → ∃ r, (u (f r)).active i x := by
    intro i x hx
    obtain ⟨z, hz, he⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (P.orbit ⟨i, x, hx⟩)))
    refine ⟨e ⟨z, hz⟩, ?_⟩
    unfold f
    rw [e.symm_apply_apply]
    exact ((u z).mem_saturation _).mp he
  let U : P.FiniteCover (Fintype.card ↥t) := ⟨u ∘ f, hcov⟩
  refine ⟨_, U, f, K ∘ f, fun r => hc (f r), fun r => hs (f r), ?_⟩
  intro r i x hx hne
  exact (FiniteCover.normalized R U r).mass_mem R (ha (f r)) hx hne

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
