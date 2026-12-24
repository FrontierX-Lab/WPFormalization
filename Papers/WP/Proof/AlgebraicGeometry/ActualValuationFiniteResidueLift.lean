import Papers.WP.Proof.AlgebraicGeometry.ActualValuationFilteredNakayama

/-! Select finitely many original equations generating the entire reduction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


theorem finite_residue_generators {R S : Type} [CommRing R] [CommRing S] [IsNoetherianRing S]
    (f : R →+* S) (s : Set R) :
    ∃ t : Set R, t.Finite ∧ t ⊆ s ∧ (Ideal.span s).map f ≤ (Ideal.span t).map f := by
  classical
  obtain ⟨u, hu, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := S) (f '' s)).mp
    (IsNoetherian.noetherian _)
  have hl (i : u) : ∃ x ∈ s, f x = i.val := hu i.property
  choose x hx hx' using hl
  refine ⟨Set.range x, Set.finite_range _, Set.range_subset_iff.mpr hx, ?_⟩
  rw [Ideal.map_span, Ideal.map_span]
  change Submodule.span S (f '' s) ≤ Submodule.span S (f '' Set.range x)
  rw [he]
  apply Submodule.span_mono
  intro i hi
  exact ⟨x ⟨i, hi⟩, Set.mem_range_self _, hx' ⟨i, hi⟩⟩

open MvPolynomial IsLocalRing

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
variable {σ : Type} [Finite σ]

local notation "P" => MvPolynomial σ V

omit [IsDomain V] [ValuationRing V] in
theorem residue_lifting [IsLocalRing V] (s : Set (P)) :
    ∃ t : Set (P), t.Finite ∧ t ⊆ s ∧
      (Ideal.span s).restrictScalars V ≤ (Ideal.span t).restrictScalars V ⊔
        maximalIdeal V • (⊤ : Submodule V (P)) := by
  let f := MvPolynomial.map (σ := σ) (residue V)
  obtain ⟨t, ht, hs, he⟩ := finite_residue_generators f s
  refine ⟨t, ht, hs, ?_⟩
  intro x hx
  have hx' : f x ∈ (Ideal.span s).map f := Ideal.mem_map_of_mem f hx
  obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective f
    (MvPolynomial.map_surjective _ residue_surjective)).mp (he hx')
  refine Submodule.mem_sup.mpr ⟨y, hy, x - y, ?_, by abel⟩
  rw [Ideal.smul_top_eq_map]
  change x - y ∈ (maximalIdeal V).map MvPolynomial.C
  rw [← ker_residue, ← MvPolynomial.ker_map, RingHom.mem_ker]
  change f (x - y) = 0
  rw [map_sub, hxy, sub_self]

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
