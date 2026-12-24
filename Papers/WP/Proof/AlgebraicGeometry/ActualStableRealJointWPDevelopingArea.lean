import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingPrimitive

/-! The finite-area condition follows by trapping all ends in finitely many actual cusp regions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped MatrixGroups UpperHalfPlane Topology ENNReal ContDiff Manifold
open Filter MeasureTheory Set
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Filling.Developing
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open Axial Axial.Classification Axial.AxisClassification
variable {Γ Δ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
   [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

theorem cofinite_of_ends (F : ℍ ≃ₜ ℍ) (e : Γ ≃* Δ)
    (hF : ∀ (a : Γ) z, F (a • z) = e a • F z) (h : ContractsEnds F Γ)
    (H : OrbitSurface Γ ≃ₜ OrbitSurface Δ)
    (hH : ∀ z, OrbitSurface.projection Δ (F z) = H (OrbitSurface.projection Γ z))
    (hf : OrbitSurface.area Γ univ ≠ ⊤) : OrbitSurface.area Δ univ ≠ ⊤ := by
  let := finite_parabolicCuspClass Γ hf
  let := Fintype.ofFinite (ParabolicCuspClass Γ)
  choose r hr hδ using fun c => h c (1 / 4) (by norm_num)
  have h0 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ c, d < r c :=
    eventually_all.mpr fun c => (gt_mem_nhds (hr c) : ∀ᶠ d in 𝓝 0, d < r c).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨δ, hsmall, hd⟩ :=
    (h0.and (show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from self_mem_nhdsWithin)).exists
  let K := deepParabolicTruncation Γ δ
  have hK : IsCompact (H '' K) :=
    (isCompact_deepParabolicTruncation Γ hf δ hd).image H.continuous
  let a := fun c => (cuspClassPrimitive Γ c).val
  let U := fun c => cuspRegion Δ (1 / 4) (e (a c))
  have hU (c : ParabolicCuspClass Γ) : OrbitSurface.area Δ (U c) ≠ ⊤ := by
    let b : primitiveParabolics Δ := ⟨e (a c), primitive_image F e hF h c⟩
    change OrbitSurface.area Δ (cuspClassRegionAt Δ (1 / 4)
      (Quotient.mk (parabolicCuspSetoid Δ) b)) ≠ ⊤
    rw [area_cuspClassRegionAt Δ _ (by norm_num) le_rfl]
    exact ENNReal.ofReal_ne_top
  have hsub : univ ⊆ (H '' K) ∪ ⋃ c, U c := by
    intro y _
    obtain ⟨x, rfl⟩ := H.surjective y
    by_cases hx : x ∈ K
    · exact Or.inl ⟨x, hx, rfl⟩
    right
    change x ∉ (parabolicThinPart Γ δ)ᶜ at hx
    rw [mem_compl_iff, not_not, parabolicThinPart_eq_cuspClassRegions] at hx
    obtain ⟨c, hc⟩ := mem_iUnion.mp hx
    rw [cuspClassRegionAt_representative] at hc
    obtain ⟨z, hz, rfl⟩ := hc
    refine mem_iUnion.mpr ⟨c, F z, ?_, hH z⟩
    change dist (F z) (e (a c) • F z) < _
    rw [← hF]
    exact hδ c z (lt_trans hz (mul_lt_mul_of_pos_left (hsmall c) (by norm_num)))
  exact ne_top_of_le_ne_top (measure_union_ne_top hK.measure_lt_top.ne
    (ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun c _ => hU c)
      (measure_iUnion_fintype_le _ _))) (measure_mono hsub)

end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
