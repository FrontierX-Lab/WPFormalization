import Papers.WP.Proof.Geometry.RelativePointFibers

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces

/-- A real nonextreme point remains nonextreme under any actual inverse contact action.
The witnessing chord may have ideal endpoints; its ACTUAL whole contact is transported. -/
theorem nonextreme_inv_contact_of_true_closure
    (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C)
    {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
    (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)
    (hpoint : ∀ x : ℍ, x ∈ fundamentalDomain Γ C o ↔ klein x ∈ affineRegion f)
    (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
    (x : fundamentalDomain Γ C o) (γ : Γ) (hx : x.val ∈ restrictedContact Γ C o γ)
    (hne : klein x ∉ (affineRegion f).extremePoints ℝ) :
    klein (γ⁻¹ • x.val) ∉ (affineRegion f).extremePoints ℝ := by
  intro hy
  have hxP := (hpoint x).mp x.property
  have hex : ∃ a ∈ affineRegion f, ∃ b ∈ affineRegion f,
      klein x ∈ openSegment ℝ a b ∧ a ≠ klein x := by
    by_contra hn
    apply hne
    refine ⟨hxP, ?_⟩
    intro a ha b hb hab
    by_contra hax
    exact hn ⟨a, ha, b, hb, hab, hax⟩
  obtain ⟨a, ha, b, hb, hseg, hax⟩ := hex
  have hab : a ≠ b := by
    intro he
    subst b
    have heq : klein x = a := by
      simpa only [openSegment_same, mem_singleton_iff] using hseg
    exact hax heq.symm
  have hA := deck_nonpos_on_true_relative_closure Γ C o f hclosure γ
  have hzeros := distanceForm_zero_endpoints_of_openSegment o (γ • o) a b (klein x)
    hseg (hA a ha) (hA b hb) ((dist_eq_iff_kleinDistanceForm_zero o (γ • o) x).mp hx.2.2)
  have haC : a ∈ closedRelativeDeckContact Γ o f γ := ⟨ha, hzeros.1⟩
  have hbC : b ∈ closedRelativeDeckContact Γ o f γ := ⟨hb, hzeros.2⟩
  have himage := kleinAction_image_closedRelativeDeckContact Γ C o f hInv hpoint hsub γ ⟨x, hx⟩
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((γ⁻¹ : Γ) : SL(2, ℝ))
  have hga : kleinAction g a ∈ affineRegion f := by
    have hh : kleinAction g a ∈ closedRelativeDeckContact Γ o f γ⁻¹ := by
      rw [← himage]
      exact ⟨a, haC, rfl⟩
    exact hh.1
  have hgb : kleinAction g b ∈ affineRegion f := by
    have hh : kleinAction g b ∈ closedRelativeDeckContact Γ o f γ⁻¹ := by
      rw [← himage]
      exact ⟨b, hbC, rfl⟩
    exact hh.1
  have hnorm (w) (hw : w ∈ affineRegion f) : ‖w‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using hsub hw
  have hseg' := kleinAction_mem_openSegment g a b (klein x) (hnorm a ha) (hnorm b hb) hab hseg
  rw [kleinAction_klein] at hseg'
  have he := hy.2 hga hgb hseg'
  apply hax
  apply kleinAction_injOn_closedDisk g (hsub ha) (hsub hxP)
  rw [kleinAction_klein]
  change kleinAction g a = klein (γ⁻¹ • x.val)
  exact he

/-- Genuine actual-H extreme vertices are invariant under ALL original q fibers.
No ideal vertex is fabricated as a point of the actual quotient. -/
theorem relative_vertex_projection_fiber_invariant
    (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C)
    {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
    (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)
    (hpoint : ∀ x : ℍ, x ∈ fundamentalDomain Γ C o ↔ klein x ∈ affineRegion f)
    (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
    (x y : fundamentalDomain Γ C o)
    (hxy : fundamentalProjection Γ C o x = fundamentalProjection Γ C o y) :
    klein x ∈ (affineRegion f).extremePoints ℝ ↔ klein y ∈ (affineRegion f).extremePoints ℝ := by
  have hnon (x y : fundamentalDomain Γ C o)
      (hxy : fundamentalProjection Γ C o x = fundamentalProjection Γ C o y)
      (hx : klein x ∉ (affineRegion f).extremePoints ℝ) :
      klein y ∉ (affineRegion f).extremePoints ℝ := by
    obtain ⟨γ, hγ, he⟩ := (fundamental_projection_fiber_contact Γ C o hInv x y).mp hxy
    have hh := nonextreme_inv_contact_of_true_closure Γ C o hInv f hclosure hpoint hsub x γ hγ hx
    simpa only [← he] using hh
  constructor
  · intro hx
    by_contra hy
    exact hnon y x hxy.symm hy hx
  · intro hy
    by_contra hx
    exact hnon x y hxy hx hy

end WP.Geometry.HyperbolicModel.ConvexDomain
