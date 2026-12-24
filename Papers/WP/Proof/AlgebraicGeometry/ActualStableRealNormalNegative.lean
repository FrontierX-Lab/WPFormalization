import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalFlag

/-! The flag detects the generator translating backwards in an inward boundary frame. -/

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


namespace OrderTrace


variable (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {j : BoundaryWall U} {a b : G}

def Negative (b : G) : Prop := ∃ y, period o ho i G y ∧
  same (matrix o ho i b) (diagonal (-y))

theorem negative_runs (h : Negative o ho i a) : Runs o ho i a := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,hx,Or.inr he⟩

theorem negative_cases (h : Runs o ho i a) :
    Negative o ho i a ∨ Negative o ho i a⁻¹ := by
  obtain ⟨x,hx,he|he⟩ := h
  · exact Or.inr ⟨x,hx,by rw [← matrix_inv, ← diagonal_inv]; exact he.inv⟩
  exact Or.inl ⟨x,hx,he⟩

variable [DiscreteTopology G]
include hG hc hv hb in
theorem directed_of_negative (hne : i ≠ j) (ha : Runs o ho i a)
    (hb' : Negative o ho j b) (D : SL(2, ℝ)) :
    0 < directed (D * a.val * D⁻¹) (D * b.val * D⁻¹) := by
  obtain ⟨x,hx,h⟩ := run_translation ha
  obtain ⟨y,hy,k⟩ := hb'
  obtain ⟨P,hP,hp⟩ := link_exists hG o ho i hc hv hb hx hy hne
  have hp' : same P P := Or.inl rfl
  have he : same (matrix o ho i b) (peripheral P y) :=
    (frame_link o ho i hP b).trans ((hp'.mul k).mul hp'.inv)
  rw [directed_conj h he]
  exact directed_pos _ hx.1 hy.1 hp

include hG hc hv hb in
theorem directed_cases (hne : i ≠ j) (ha : Runs o ho i a) (hb' : Runs o ho j b) :
    (Negative o ho j b ∧ ∀ D : SL(2, ℝ), 0 < directed (D * a.val * D⁻¹) (D * b.val * D⁻¹)) ∨
    (¬Negative o ho j b ∧ ∀ D : SL(2, ℝ), directed (D * a.val * D⁻¹) (D * b.val * D⁻¹) < 0) := by
  by_cases h : Negative o ho j b
  · exact Or.inl ⟨h,directed_of_negative hG o ho i hc hv hb hne ha h⟩
  refine Or.inr ⟨h,?_⟩
  intro D
  have hp := directed_of_negative hG o ho i hc hv hb hne ha
    ((negative_cases o ho j hb').resolve_left h) D
  rw [Subgroup.coe_inv,show D * b.val⁻¹ * D⁻¹ = (D * b.val * D⁻¹)⁻¹ by group,
      directed_inv,neg_pos] at hp
  exact hp

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
