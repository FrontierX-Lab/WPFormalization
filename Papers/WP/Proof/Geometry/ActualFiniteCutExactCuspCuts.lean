import Papers.WP.Proof.Geometry.FinitePrimitiveCapExclusion
import Papers.WP.Proof.Geometry.ActualFiniteCutMeetingCuspLifts
import Papers.WP.Proof.Geometry.AffineFrontierSegments

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut
open PrimitiveAxisBridge ConvexDomain Axial.AxisClassification
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

include hs hd

local notation "Γ" => pieceGroup Δ F z
local notation "o" => finiteCutInteriorCoreCenter Δ F z hz hf
local notation "e" => finiteCutCoreDepth Δ F z hz
local notation "S" => relativeMeetingPrimitiveFinset Δ F z hz hf hs hd
local notation "D" => relativeFiniteCutDomain Δ F z hz hf

/-- Small movers meeting the TRUE domain belong to the original finite meeting family
by its exact definition; no compact-low replacement or whole-group area is required. -/
theorem relative_small_primitive_mem_meeting (δ : ℝ) (hδe : δ < e)
    (β : Γ) (hβ : β ∈ primitiveParabolics Γ) (x : ℍ)
    (hxD : x ∈ D) (hxβ : x ∈ displacementRegion (β : SL(2, ℝ)) δ) : β ∈ S := by
  apply (mem_relativeMeetingPrimitiveFinset Δ F z hz hf hs hd β).mpr
  refine ⟨hβ, x, ?_, hxD⟩
  change dist x ((β : SL(2, ℝ)) • x) ≤ 2 * e
  change dist x ((β : SL(2, ℝ)) • x) < 2 * δ at hxβ
  linarith

/-- A depth bound depends on the same given closed polygon and actual S, before ANY
corner primitive/frame family is selected. Nonideal poles are genuinely excluded. -/
theorem relative_extra_primitive_pole_depth {ι : Type*} [Finite ι]
    (ℓ : ι → ℂ →ᴬ[ℝ] ℝ) (hpoint : ∀ x : ℍ, x ∈ D ↔ klein x ∈ affineRegion ℓ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < e ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      ∀ (β : Γ) (hβ : β ∈ primitiveParabolics Γ) (x : ℍ),
        x ∈ D → x ∈ displacementRegion (β : SL(2, ℝ)) δ →
          actualPrimitivePole Γ β hβ ∈ affineRegion ℓ := by
  have hS (β : Γ) (hβS : β ∈ S) : β ∈ primitiveParabolics Γ :=
    ((mem_relativeMeetingPrimitiveFinset Δ F z hz hf hs hd β).mp hβS).1
  obtain ⟨E, hE, _hEe, hexclude⟩ := exists_depth_excluding_finite_primitive_poles Γ S hS
    (affineRegion ℓ) (isClosed_affineRegion ℓ)
  let ε := min E e / 2
  have hε : 0 < ε := by
    dsimp [ε]
    exact div_pos (lt_min hE (finiteCutCoreDepth_pos Δ F z hz)) (by norm_num)
  have hεe : ε < e := by dsimp [ε]; linarith [min_le_right E e, finiteCutCoreDepth_pos Δ F z hz]
  have hεE : ε ≤ E := by dsimp [ε]; linarith [min_le_left E e, hE]
  refine ⟨ε, hε, hεe, fun δ hδ hδε β hβ x hxD hxβ => ?_⟩
  have hβS := relative_small_primitive_mem_meeting Δ F z hz hf hs hd δ
    (hδε.trans_lt hεe) β hβ x hxD hxβ
  by_contra hpole
  exact disjoint_left.mp (hexclude δ hδ (hδε.trans hεE) β hβS hpole)
    ⟨x, hxβ, rfl⟩ ((hpoint x).mp hxD)

/-- Universal same-polygon hcut: ε is produced BEFORE all matching actual corner
families. Every original primitive cap is accounted for, with orientation inversion exact. -/
theorem relative_exact_cusp_cut_bound {ι : Type*} [Finite ι]
    (ℓ : ι → ℂ →ᴬ[ℝ] ℝ) (hcenter : klein o ∈ interior (affineRegion ℓ))
    (hpoint : ∀ x : ℍ, x ∈ D ↔ klein x ∈ affineRegion ℓ)
    (hsub : affineRegion ℓ ⊆ closedBall (0 : ℂ) 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < e ∧
      ∀ (γ : {i : Fin (affineVertices ℓ).card //
          ‖orderedAffineVertex ℓ (klein o) hcenter i‖ = 1} → Γ)
        (P : {i : Fin (affineVertices ℓ).card //
          ‖orderedAffineVertex ℓ (klein o) hcenter i‖ = 1} → SL(2, ℝ))
        (q : {i : Fin (affineVertices ℓ).card //
          ‖orderedAffineVertex ℓ (klein o) hcenter i‖ = 1} → ℝ),
        (∀ i, γ i ∈ primitiveParabolics Γ) → (∀ i, q i ≠ 0) →
        (∀ i, inFrame (P i) (γ i) = unipotent (q i) ∨ inFrame (P i) (γ i) = -unipotent (q i)) →
        (∀ i : {i : Fin (affineVertices ℓ).card // ‖orderedAffineVertex ℓ (klein o) hcenter i‖ = 1},
          orderedAffineVertex ℓ (klein o) hcenter i =
          kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I) →
        ∀ δ : ℝ, 0 < δ → δ ≤ ε →
          D ∩ (OrbitSurface.projection Γ ⁻¹' deepParabolicTruncation Γ δ) =
            D \ ⋃ i : {i : Fin (affineVertices ℓ).card //
              ‖orderedAffineVertex ℓ (klein o) hcenter i‖ = 1},
                {x : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • x).im} := by
  obtain ⟨ε, hε, hεe, hpoles⟩ := relative_extra_primitive_pole_depth Δ F z hz hf hs hd ℓ hpoint
  refine ⟨ε, hε, hεe, fun γ P q hprim hq hform hpole δ hδ hδε => ?_⟩
  ext x
  constructor
  · rintro ⟨hxD, hxdeep⟩
    refine ⟨hxD, fun hx => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hsmall := (mem_displacementRegion_iff_actual_height (P i) (γ i) (q i) δ hδ
      (hform i) x).mpr hi
    exact hxdeep ⟨x, rfl, γ i, (hprim i).1, (hprim i).2.1, hsmall⟩
  · rintro ⟨hxD, hnot⟩
    refine ⟨hxD, fun hthin => ?_⟩
    obtain ⟨β, hβ, hxβ⟩ := exists_primitive_small_mover_at_lift Γ δ x hthin
    have hβpole := hpoles δ hδ hδε β hβ x hxD hxβ
    obtain ⟨i, hi | hi⟩ := primitive_with_pole_in_affine_eq_vertex_or_inv Γ ℓ (klein o)
      hcenter hsub γ P q hprim hq hform hpole β hβ hβpole
    · exact hnot (mem_iUnion.mpr ⟨i, (mem_displacementRegion_iff_actual_height
        (P i) (γ i) (q i) δ hδ (hform i) x).mp (hi ▸ hxβ)⟩)
    · have hxγ : x ∈ displacementRegion (γ i : SL(2, ℝ)) δ := by
        simpa only [hi, Subgroup.coe_inv, displacementRegion_inv] using hxβ
      exact hnot (mem_iUnion.mpr ⟨i, (mem_displacementRegion_iff_actual_height
        (P i) (γ i) (q i) δ hδ (hform i) x).mp hxγ⟩)

end WP.Geometry.HyperbolicModel.FiniteCut
