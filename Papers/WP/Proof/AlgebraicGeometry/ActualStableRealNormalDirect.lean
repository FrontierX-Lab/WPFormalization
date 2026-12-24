import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalSlope

/-! A ray with first event at a direct boundary exit has no other wall or deck events. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods

variable [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)

include hG hc hv hb in
theorem after_wall {s t v : ℝ} {j : BoundaryWall U} (hn : i ≠ j)
    (ht : 0 ≤ t) (hj : ray o ho i s t ∈ j.val) (htv : t < v)
    (g : G) (u : ℝ) (hu : 0 ≤ u) (huv : u < v) :
    g • ray o ho i s u ≠ ray o ho i s v := by
  intro h
  have he := passes _ s t v (path_starts o ho i j hc hv hb hn s)
    ((path_zero_iff o ho i j s t).mp hj) ht htv
  rw [mul_smul] at he
  have h₀ : ray o ho i s v ∈ wallOutside U o ho j := he
  have h₁ : ray o ho i s u ∈ wallOutside U o ho (move hG g⁻¹ j) := by
    have h' := (wallOutside_covariant G U hG hv o ho g⁻¹ j _).mpr h₀
    change g⁻¹ • ray o ho i s v ∈ _ at h'
    rwa [← h, inv_smul_smul] at h'
  have hu' : 0 < u := by
    rcases hu.eq_or_lt with hu|hu
    · subst u
      exact (Set.disjoint_left.mp (wallOutside_disjoint_domain U hv o ho _) h₁
        (hc.frontier_subset (i.property.choose_spec.2 (ray_begin o ho i s)))).elim
    exact hu
  have h₂ := shadow_mem o ho i j hc hv (ht.trans_lt htv) h₀
  have h₃ := shadow_mem o ho i _ hc hv hu' h₁
  have h₄ := (shadow_disjoint o ho i hc hv hb).eq (not_disjoint_iff.mpr ⟨s, h₃, h₂⟩)
  have hs := slope_stabilizer hG o ho j g⁻¹ h₄ (ray o ho i s v)
  have h' : g⁻¹ • ray o ho i s v = ray o ho i s u := by rw [← h, inv_smul_smul]
  rw [h'] at hs
  exact (slope_strict o ho i hc hv j h₂ huv).ne hs.symm

include hc hv hb in
theorem first_direct {j : BoundaryWall U} {s : ℝ}
    (h : first (event hG o ho i) j s) (hj : ∀ g : G, move hG g i ≠ j)
    {k : BoundaryWall U} (hk : s ∈ region (event hG o ho i) k) : j = k := by
  obtain ⟨t, ht, hm⟩ := h
  obtain ⟨v, hv'⟩ := hk
  by_contra hn
  have hlt : t < v := by
    apply lt_of_le_of_ne (hm _ _ hv')
    rintro rfl
    obtain ⟨_, _, h₀, h₁⟩ := event_separates hG o ho i hb j k s _ ht hv' hn
    exact h₁.not_ge (hm _ _ h₀)
  obtain ⟨hi, ht', h|⟨g, hg, _⟩⟩ := ht
  · rcases hv'.2.2 with hv''|⟨g, _, u, hu, huv, he⟩
    · have hs := (wall_region o ho i j hc hv hb hi s).mp ⟨t, ht', h⟩
      have hs' := (wall_region o ho i k hc hv hb hv'.1 s).mp ⟨v, hv'.2.1, hv''⟩
      exact Set.disjoint_left.mp (shadow_disjoint o ho i hc hv hb hn) hs hs'
    exact after_wall hG o ho i hc hv hb hi ht' h hlt g u hu huv he
  exact hj g hg

end WP.Geometry.HyperbolicGaps.Normal
