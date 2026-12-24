import Papers.WP.Proof.V5.ShortCurves.Proofs.ConnectedCollar.Cover
import Papers.WP.Proof.V5.ShortCurves.Proofs.CollarExcursions.Components

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.ConnectedCollar
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry Set Metric
open WP.V5.Stage1.CollarExcursions WP.V5.Stage1.NativeSeparation

lemma source_standard_width_pos (B : BorderedGeometry.{u,v}) (α : B.curves.Primitive) :
    0 < Real.arsinh (1/Real.sinh (B.curves.length α/2)) := by
  apply Real.arsinh_pos_iff.mpr
  exact one_div_pos.mpr (Real.sinh_pos_iff.mpr (half_pos (B.curves.representative α).period_pos))

/-- A continuous actual upstairs path over a connected source collar arc
stays in the collar lift containing its initial point. The lift cover and
precise invariance are proved, rather than supplied as assumptions. -/
theorem source_connected_path_stays_in_tube (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (α : B.curves.Primitive) (hsimple : SimpleTrace B α)
    (f : ℝ → ℍ) (hf : Continuous f) (s : Set ℝ) (hs : IsPreconnected s)
    (hproj : ∀ t ∈ s, infDist (B.surface.project (f t)) (B.curves.trace α) <
      Real.arsinh (1/Real.sinh (B.curves.length α/2)))
    (t₀ : ℝ) (ht₀ : t₀ ∈ s)
    (hstart : infDist (f t₀) (range (B.curves.representative α).axis) <
      Real.arsinh (1/Real.sinh (B.curves.length α/2))) :
    ∀ t ∈ s, infDist (f t) (range (B.curves.representative α).axis) <
      Real.arsinh (1/Real.sinh (B.curves.length α/2)) := by
  let U := fun δ : B.surface.Γ => {t : ℝ | infDist (δ.val (f t))
    (range (B.curves.representative α).axis) <
      Real.arsinh (1/Real.sinh (B.curves.length α/2))}
  have hopen (δ : B.surface.Γ) : IsOpen (U δ) :=
    isOpen_lt ((continuous_infDist_pt _).comp (δ.val.continuous.comp hf)) continuous_const
  have hdis (δ η : B.surface.Γ) : U δ=U η ∨ Disjoint (U δ) (U η) := by
    rcases source_tube_preimages_eq_or_disjoint B α hsimple δ η with he | hd
    · exact Or.inl (congrArg (fun A : Set ℍ => f ⁻¹' A) he)
    · exact Or.inr (hd.preimage f)
  have hcover : s ⊆ ⋃ δ, U δ := by
    intro t ht
    obtain ⟨δ,hδ⟩ := (source_tube_mem_iff B hc α _ (f t)).mp (hproj t ht)
    exact mem_iUnion.mpr ⟨δ,hδ⟩
  have hsub := preconnected_subset_open_member U hopen hdis s hs hcover 1
    ⟨t₀,ht₀,hstart⟩
  exact hsub

lemma source_project_deck_eq (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (δ : S.Γ) (z : ℍ) : S.project (δ.val z)=S.project z :=
  ((S.fibers z (hc ▸ mem_univ _) _ (hc ▸ mem_univ _)).mpr ⟨δ,rfl⟩).symm

/-- The ORIGINAL complete beta axis has a fixed actual deck translate that
stays in one ORIGINAL alpha collar lift throughout its connected excursion. -/
theorem actual_excursion_fixed_lift (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (α β : B.curves.Primitive) (hsimple : SimpleTrace B α)
    (s : ℝ) (hs : curveParam B β s ∈ B.curves.trace α) :
    ∃ δ : B.surface.Γ, ∃ t : ℝ,
      δ.val ((B.curves.representative β).axis s)=(B.curves.representative α).axis t ∧
      ∀ u ∈ excursion B α β (Real.arsinh (1/Real.sinh (B.curves.length α/2))) s,
        infDist (δ.val ((B.curves.representative β).axis u))
          (range (B.curves.representative α).axis) <
          Real.arsinh (1/Real.sinh (B.curves.length α/2)) := by
  have hcross := hs
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := hs
  obtain ⟨δ,hδ⟩ := (B.surface.fibers _ ((B.curves.representative β).in_domain s)
    _ ((B.curves.representative α).in_domain t)).mp ht.symm
  refine ⟨δ,t,hδ,?_⟩
  apply source_connected_path_stays_in_tube B hc α hsimple
    (fun u => δ.val ((B.curves.representative β).axis u))
    (δ.val.continuous.comp (B.curves.representative β).isometry.continuous) _
    isPreconnected_connectedComponentIn
  · intro u hu
    rw [source_project_deck_eq B.surface hc δ]
    exact excursion_subset_tube B α β _ s hu
  · exact crossing_mem_excursion B α β _ (source_standard_width_pos B α) s
      hcross
  · rw [hδ,infDist_zero_of_mem (mem_range_self t)]
    exact source_standard_width_pos B α

end WP.V5.Stage1.ConnectedCollar
