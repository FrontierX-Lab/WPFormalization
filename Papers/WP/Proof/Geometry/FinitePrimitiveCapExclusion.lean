import Papers.WP.Proof.Geometry.ActualIdealTruncation
import Papers.WP.Proof.Geometry.CompactConvexOrderedPolygon
import Mathlib.Analysis.Convex.Strict.Extreme

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicDirichlet

/-- The whole framed cap eventually avoids ANY closed set not containing its actual pole. -/
theorem exists_height_cap_disjoint_closed (P : SL(2, ℝ)) (A : Set ℂ)
    (hA : IsClosed A)
    (hpole : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I ∉ A) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ H : ℝ, Y < H → Disjoint (actualClosedCuspCap P H) A := by
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp (hA.isOpen_compl.mem_nhds hpole)
  obtain ⟨Y, hY, hcap⟩ := exists_height_closed_cap_subset P ε hε
  exact ⟨Y, hY, fun H hH => disjoint_left.mpr fun _ hx hxA => hs (hcap H hH hx) hxA⟩

/-- One depth excludes all finite actual primitives whose poles are outside the given
closed set. Neither that set nor the family is required to be a whole-group polygon. -/
theorem exists_depth_excluding_finite_primitive_poles (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (S : Finset Γ)
    (hS : ∀ β ∈ S, β ∈ primitiveParabolics Γ) (A : Set ℂ) (hA : IsClosed A) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 8 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      ∀ (β : Γ) (hβS : β ∈ S),
        let hβ := hS β hβS
        actualPrimitivePole Γ β hβ ∉ A →
          Disjoint (klein '' displacementRegion (β : SL(2, ℝ)) δ) A := by
  classical
  let prim (β : S) := hS β β.property
  let J := {β : S // actualPrimitivePole Γ β (prim β) ∉ A}
  let P (j : J) := actualPrimitiveFrame Γ j.val (prim j.val)
  let q (j : J) := actualPrimitivePeriod Γ j.val (prim j.val)
  choose Y hY hcap using fun j : J => exists_height_cap_disjoint_closed (P j) A hA j.property
  obtain ⟨ε, hε, hεe, hh⟩ := exists_uniform_horocycle_depth q Y
    (fun j => (actualPrimitiveFrame_spec Γ j.val (prim j.val)).1) hY
  refine ⟨ε, hε, hεe, fun δ hδ hδε β hβS hpole => disjoint_left.mpr ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hxA
  let j : J := ⟨⟨β, hβS⟩, hpole⟩
  have hheight := (mem_displacementRegion_iff_actual_height (P j) β (q j) δ hδ
    (actualPrimitiveFrame_spec Γ β (prim j.val)).2 x).mp hx
  have hK : klein x ∈ actualClosedCuspCap (P j) (actualHorocycleHeight (q j) δ) :=
    subset_closure ⟨x, hheight.le, rfl⟩
  exact disjoint_left.mp (hcap j _ ((hh j).trans_le
    (actualHorocycleHeight_le_of_depth_le (q j) hδ hδε))) hK hxA

/-- The true parabolic truncation removes ALL original primitive displacement regions
at this lift. The primitive reduction includes the actual deck conjugation. -/
theorem domain_deep_eq_remove_all_primitive_regions (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (D : Set ℍ) (δ : ℝ) :
    D ∩ (OrbitSurface.projection Γ ⁻¹' deepParabolicTruncation Γ δ) =
      D \ ⋃ β : {β : Γ // β ∈ primitiveParabolics Γ}, displacementRegion (β.val : SL(2, ℝ)) δ := by
  ext x
  constructor
  · rintro ⟨hxD, hxdeep⟩
    refine ⟨hxD, fun hx => ?_⟩
    obtain ⟨β, hβ⟩ := mem_iUnion.mp hx
    exact hxdeep ⟨x, rfl, β.val, β.property.1, β.property.2.1, hβ⟩
  · rintro ⟨hxD, hxnot⟩
    refine ⟨hxD, fun hxthin => ?_⟩
    obtain ⟨β, hβ, hxβ⟩ := exists_primitive_small_mover_at_lift Γ δ x hxthin
    exact hxnot (mem_iUnion.mpr ⟨⟨β, hβ⟩, hxβ⟩)

/-- A primitive pole lying in a genuine disk-bounded affine polygon is one of its
ACTUAL ordered extreme vertices. Matching given corner primitives then agree up to inverse. -/
theorem primitive_with_pole_in_affine_eq_vertex_or_inv (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {ι : Type*} [Finite ι]
    (ℓ : ι → ℂ →ᴬ[ℝ] ℝ) (c : ℂ)
    (hc : c ∈ interior (WP.Geometry.FiniteHalfspaces.affineRegion ℓ))
    (hsub : WP.Geometry.FiniteHalfspaces.affineRegion ℓ ⊆ closedBall (0 : ℂ) 1)
    (γ : {i : Fin (WP.Geometry.FiniteHalfspaces.affineVertices ℓ).card //
      ‖ConvexDomain.orderedAffineVertex ℓ c hc i‖ = 1} → Γ)
    (P : {i : Fin (WP.Geometry.FiniteHalfspaces.affineVertices ℓ).card //
      ‖ConvexDomain.orderedAffineVertex ℓ c hc i‖ = 1} → SL(2, ℝ))
    (q : {i : Fin (WP.Geometry.FiniteHalfspaces.affineVertices ℓ).card //
      ‖ConvexDomain.orderedAffineVertex ℓ c hc i‖ = 1} → ℝ)
    (hprim : ∀ i, γ i ∈ primitiveParabolics Γ) (hq : ∀ i, q i ≠ 0)
    (hform : ∀ i, inFrame (P i) (γ i) = unipotent (q i) ∨
      inFrame (P i) (γ i) = -unipotent (q i))
    (hpole : ∀ i : {i : Fin (WP.Geometry.FiniteHalfspaces.affineVertices ℓ).card //
      ‖ConvexDomain.orderedAffineVertex ℓ c hc i‖ = 1}, ConvexDomain.orderedAffineVertex ℓ c hc i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
    (β : Γ) (hβ : β ∈ primitiveParabolics Γ)
    (hβpole : actualPrimitivePole Γ β hβ ∈ WP.Geometry.FiniteHalfspaces.affineRegion ℓ) :
    ∃ i, β = γ i ∨ β = (γ i)⁻¹ := by
  have hv : actualPrimitivePole Γ β hβ ∈
      (WP.Geometry.FiniteHalfspaces.affineVertices ℓ : Set ℂ) := by
    rw [WP.Geometry.FiniteHalfspaces.coe_affineVertices]
    apply inter_extremePoints_subset_extremePoints_of_subset (𝕜 := ℝ) hsub
    refine ⟨hβpole, ?_⟩
    rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere]
    simpa only [mem_sphere, dist_zero_right] using actualPrimitivePole_norm Γ β hβ
  rw [← ConvexDomain.orderedAffineVertex_range ℓ c hc] at hv
  obtain ⟨j, hj⟩ := hv
  let i : {i : Fin (WP.Geometry.FiniteHalfspaces.affineVertices ℓ).card //
      ‖ConvexDomain.orderedAffineVertex ℓ c hc i‖ = 1} :=
    ⟨j, by rw [hj]; exact actualPrimitivePole_norm Γ β hβ⟩
  refine ⟨i, primitive_eq_or_inv_of_fixed_cusp_pole Γ (γ i) (hprim i) (P i) (q i)
    (hq i) (hform i) β hβ ?_⟩
  rw [← hpole i]
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (β : SL(2, ℝ)))
    (ConvexDomain.orderedAffineVertex ℓ c hc j) = _
  rw [hj]
  exact actualPrimitivePole_fixed Γ β hβ

end WP.Geometry.HyperbolicDirichlet
