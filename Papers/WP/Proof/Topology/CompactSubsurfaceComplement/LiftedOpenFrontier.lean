import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.LiftedFrontierCircle

/-! A continuous lift of an open parametrization of a frontier component
is locally isolated in the full inverse image of that frontier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
universe u v w t

namespace WP.V5.Stage1.SupportRelativeCandidate

/-- If the real parameter maps openly to the original frontier component,
its upstairs sheet locally contains every nearby lifted frontier point. -/
theorem lifted_open_parametrization_range_locally_isolated
    {D : Type u} {A : Type v} {E : Type w} {B : Type t} [TopologicalSpace D] [TopologicalSpace A]
    [TopologicalSpace E] [TopologicalSpace B] {q : E → B} (hq : Continuous q)
    (hLocalQ : ∀ y, ∃ V : Set E, IsOpen V ∧ y ∈ V ∧ InjOn q V)
    (S S₀ : Set B) (g : A ≃ₜ S₀) (r : D → A) (hr : IsOpenMap r) (f : C(D,E))
    (hLift : ∀ d, q (f d) = (g (r d)).val)
    (hIso : ∀ p ∈ S₀, ∃ U : Set B, IsOpen U ∧ p ∈ U ∧ U ∩ S ⊆ S₀) :
    ∀ y ∈ range f, ∃ V : Set E, IsOpen V ∧ y ∈ V ∧ V ∩ q ⁻¹' S ⊆ range f := by
  rintro _ ⟨d,rfl⟩
  obtain ⟨V,hV,hy,hInj⟩ := hLocalQ (f d)
  let T : Set S₀ := g '' (r '' (f ⁻¹' V))
  have hT : IsOpen T := g.isOpenMap _ (hr _ (hV.preimage f.continuous))
  obtain ⟨R,hR,hRT⟩ := IsInducing.subtypeVal.isOpen_iff.mp hT
  obtain ⟨U,hU,hp,hUS⟩ := hIso _ (g (r d)).property
  let O := V ∩ q ⁻¹' (U ∩ R)
  refine ⟨O,hV.inter ((hU.inter hR).preimage hq),⟨hy,?_⟩,?_⟩
  · change q (f d) ∈ U ∩ R
    rw [hLift]
    refine ⟨hp,?_⟩
    change g (r d) ∈ (Subtype.val : S₀ → B) ⁻¹' R
    rw [hRT]
    exact mem_image_of_mem g (mem_image_of_mem r hy)
  · rintro y ⟨hyO,hyS⟩
    have hqY : q y ∈ S₀ := hUS ⟨hyO.2.1,hyS⟩
    let b : S₀ := ⟨q y,hqY⟩
    have hb : b ∈ T := by
      rw [←hRT]
      exact hyO.2.2
    obtain ⟨_,⟨c,hc,rfl⟩,he⟩ := hb
    exact ⟨c,hInj hc hyO.1 ((hLift c).trans (congrArg Subtype.val he))⟩

end WP.V5.Stage1.SupportRelativeCandidate
