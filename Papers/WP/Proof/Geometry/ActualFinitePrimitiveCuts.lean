import Papers.WP.Proof.Geometry.ActualHorocycleCutArcs

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

namespace WP.Geometry.HyperbolicDirichlet

/-- The true depth cut is exactly the finite set of ORIGINAL primitive displacement
constraints. Finiteness enumerates all meeting lifts, not just projected cusp classes. -/
theorem mem_actualTruncatedCell_iff_finite_primitive (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8))
    (δ : ℝ) (hδe : δ < 1 / 8) (z : ℍ) :
    z ∈ actualTruncatedCell Γ o δ ↔ z ∈ dirichletCell Γ o ∧
      ∀ γ ∈ finiteMeetingPrimitiveLifts Γ hf o ho, 2 * δ ≤ dist z ((γ : SL(2, ℝ)) • z) := by
  constructor
  · rintro ⟨hzD, hzcore⟩
    refine ⟨hzD, fun γ hγ => le_of_not_gt fun hsmall => ?_⟩
    have hprim := ((mem_finiteMeetingPrimitiveLifts Γ hf o ho γ).mp hγ).1
    exact hzcore ⟨z, rfl, γ, hprim.1, hprim.2.1, hsmall⟩
  · rintro ⟨hzD, hfinite⟩
    refine ⟨hzD, fun hthin => ?_⟩
    obtain ⟨γ, hγ, hsmall⟩ := exists_primitive_small_mover_at_lift Γ δ z hthin
    have hmeet : γ ∈ finiteMeetingPrimitiveLifts Γ hf o ho := by
      apply (mem_finiteMeetingPrimitiveLifts Γ hf o ho γ).mpr
      refine ⟨hγ, z, ?_, hzD⟩
      change dist z ((γ : SL(2, ℝ)) • z) ≤ 1 / 4
      change dist z ((γ : SL(2, ℝ)) • z) < 2 * δ at hsmall
      linarith
    have hh := hfinite γ hmeet
    change dist z ((γ : SL(2, ℝ)) • z) < 2 * δ at hsmall
    exact (not_lt_of_ge hh) hsmall

/-- At any genuine sufficiently small parabolic displacement boundary, no other
parabolic primitive can move the original point below the same depth. This does not
exclude hyperbolic small movers or claim full deck injectivity. -/
theorem projection_mem_core_of_primitive_boundary (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (δ : ℝ) (hδquarter : δ < 1 / 4) (z : ℍ)
    (hz : dist z ((γ : SL(2, ℝ)) • z) = 2 * δ) :
    OrbitSurface.projection Γ z ∈ deepParabolicTruncation Γ δ := by
  intro hthin
  obtain ⟨β, hβ, hzβ⟩ := exists_primitive_small_mover_at_lift Γ δ z hthin
  have hc := deck_commute_of_small_displacement Γ γ β z (by linarith [hz])
    (by change dist z ((β : SL(2, ℝ)) • z) < 2 * δ at hzβ; linarith)
  rcases primitive_parabolic_eq_or_inv_of_commute Γ γ β hγ.1 hγ.2.1 hγ.2.2
    hβ.1 hβ.2.2 hc with he | he
  · change dist z ((β : SL(2, ℝ)) • z) < 2 * δ at hzβ
    rw [he] at hzβ
    linarith
  · rw [he] at hzβ
    have hh : z ∈ displacementRegion γ δ := by
      simpa only [Subgroup.coe_inv, displacementRegion_inv] using hzβ
    change dist z ((γ : SL(2, ℝ)) • z) < 2 * δ at hh
    linarith

/-- The exact original thin region of every actual primitive lies in the complement
of the true upstairs core lift, regardless of where that primitive is listed. -/
theorem primitive_displacement_subset_truncated_compl (Γ : Subgroup SL(2, ℝ))
    (o : ℍ) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (δ : ℝ) :
    displacementRegion (γ : SL(2, ℝ)) δ ⊆ (actualTruncatedCell Γ o δ)ᶜ := by
  intro z hsmall hz
  exact hz.2 ⟨z, rfl, γ, hγ.1, hγ.2.1, hsmall⟩

end WP.Geometry.HyperbolicDirichlet
