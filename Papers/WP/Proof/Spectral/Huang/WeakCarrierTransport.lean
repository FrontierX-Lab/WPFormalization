import Papers.WP.Proof.Geometry.SourceBorderedClassics.PrimitiveBoundary
import Papers.WP.Proof.Local.BoundaryWords.SourceTraces
import Papers.WP.Proof.Spectral.Funnel.NativeCoreRouting.CrossUniverseFilling

/-! Comparison of primitive classes on two presentations of the same
convex orbit domain. The measures and assigned Euler labels may differ. -/
noncomputable section
universe u v w z
open Set
open scoped UpperHalfPlane

namespace WP.V5.Spectral.RecordsProof
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Spectral.NativeCoreRouting
open WP.V5.Stage1.BorderedClassics WP.V5.Local.BoundaryWords

private theorem axis_on_same_domain {G H : Subgroup DeckIsometry} {C D : Set ℍ}
    (hg : G = H) (hc : C = D) (a : PrimitiveAxis G C) :
    ∃ b : PrimitiveAxis H D, b.axis = a.axis ∧ b.period = a.period := by
  subst H D
  exact ⟨a, rfl, rfl⟩

/-- Every primitive class of the given quotient is represented on the
geometric model by the same axis and the same primitive period. -/
theorem transport_catalogue (B : BorderedGeometry.{u, v}) (M : BorderedGeometry.{w, z})
    (hG : B.surface.Γ = M.surface.Γ) (hD : B.surface.domain = M.surface.domain)
    (e : B.surface.Point ≃ₜ M.surface.Point)
    (he : ∀ x ∈ B.surface.domain, e (B.surface.project x) = M.surface.project x) :
    ∃ t : B.curves.Primitive ↪ M.curves.Primitive, ∀ γ,
      M.curves.length (t γ) = B.curves.length γ ∧
        M.curves.trace (t γ) = e '' B.curves.trace γ := by
  have hrep (γ : B.curves.Primitive) : ∃ δ : M.curves.Primitive,
      M.curves.length δ = B.curves.length γ ∧ M.curves.trace δ = e '' B.curves.trace γ := by
    obtain ⟨b, hb, hp⟩ := axis_on_same_domain hG hD (B.curves.representative γ)
    refine ⟨M.curves.classOf b, (M.curves.period_class b).trans hp, ?_⟩
    rw [PrimitiveGeometry.trace, M.curves.trace_class, hb, PrimitiveGeometry.trace, image_image]
    apply EqOn.image_eq
    rintro _ ⟨s, rfl⟩
    exact (he _ ((B.curves.representative γ).in_domain s)).symm
  choose t ht using hrep
  have hi : Function.Injective t := by
    intro γ δ h
    apply source_primitive_trace_injective B
    apply Set.image_injective.mpr e.injective
    rw [← (ht γ).2, ← (ht δ).2, h]
  exact ⟨⟨t, hi⟩, ht⟩

/-- Transport both the short-curve count and the full boundary-incidence
information used in the filling perimeter inequality. -/
theorem transport_fillings (B : BorderedGeometry.{u, v}) (M : BorderedGeometry.{w, z})
    (hG : B.surface.Γ = M.surface.Γ) (hD : B.surface.domain = M.surface.domain)
    (e : B.surface.Point ≃ₜ M.surface.Point)
    (he : ∀ x ∈ B.surface.domain, e (B.surface.project x) = M.surface.project x)
    (ho : (interior B.surface.domain).Nonempty)
    (R : BoundaryRealization B) (Q : BoundaryRealization M) :
    (∀ T, (B.curves.short T).card ≤ (M.curves.short T).card) ∧
    boundaryLength R ≤ boundaryLength Q ∧
    ∀ γ : B.curves.Primitive, FullFilling B R γ →
      ∃ δ : M.curves.Primitive, FullFilling M Q δ ∧ M.curves.length δ = B.curves.length γ := by
  obtain ⟨t, ht⟩ := transport_catalogue B M hG hD e he
  have hfront : e '' intrinsicBoundary B = intrinsicBoundary M := by
    rw [intrinsicBoundary, intrinsicBoundary, image_image, ← hD]
    exact EqOn.image_eq fun _ hx => he _ (B.surface.domain_closed.frontier_subset hx)
  have hI : (intrinsicInterior M).Nonempty := by
    rw [WP.External.ShortFillingGeometry.intrinsicInterior, ← hD]
    exact ho.image _
  have hidx (j : Fin B.boundaries) : ∃ i, Q.curve i = t (R.curve j) := by
    rcases source_primitive_interior_or_boundary M Q hI (t (R.curve j)) with h | h
    · obtain ⟨p, hp⟩ : (B.curves.trace (R.curve j)).Nonempty :=
        (range_nonempty _).image _
      have hpB : p ∈ intrinsicBoundary B := R.cover ▸ mem_iUnion.mpr ⟨j, hp⟩
      have hpM : e p ∈ intrinsicBoundary M := hfront ▸ mem_image_of_mem e hpB
      have hpI : e p ∈ intrinsicInterior M := h ((ht _).2.symm ▸ mem_image_of_mem e hp)
      exact (Set.disjoint_left.mp (intrinsicInterior_disjoint_intrinsicBoundary M) hpI hpM).elim
    · exact h
  choose idx hidx using hidx
  have hi : Function.Injective idx := by
    intro j k hjk
    apply R.injective
    apply t.injective
    rw [← hidx, ← hidx, hjk]
  let i : Fin B.boundaries ↪ Fin M.boundaries := ⟨idx, hi⟩
  refine ⟨?_, ?_, ?_⟩
  · intro T
    rw [← Finset.card_map (f := t)]
    apply Finset.card_le_card
    intro δ hδ
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp hδ
    exact (M.curves.mem_short T _).mpr
      ((ht γ).1.trans_le ((B.curves.mem_short T _).mp hγ))
  · unfold boundaryLength
    calc
      _ = ∑ j, M.curves.length (Q.curve (i j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show Q.curve (i j) = _ from hidx j, (ht _).1]
      _ = ∑ j ∈ Finset.univ.map i, M.curves.length (Q.curve j) :=
        (Finset.sum_map Finset.univ i (fun j => M.curves.length (Q.curve j))).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => (M.curves.representative (Q.curve j)).period_pos.le)
  · intro γ hγ
    refine ⟨t γ, fullFilling_of_homeomorph_trace_across e R Q idx ?_ γ _ (ht γ).2.symm hγ,
      (ht γ).1⟩
    intro j
    rw [hidx, (ht _).2]

end WP.V5.Spectral.RecordsProof
