import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedCuspPrimitive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedCuspCorridor

/-! Topological transport preserves deep ends without a regularity hypothesis. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open Function.Periodic
open scoped UpperHalfPlane Manifold

namespace Filling
open WP.Geometry.HyperbolicModel IsManifold


variable (Γ Δ : Subgroup SL₂) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
local notation "π₀" => OrbitSurface.projection Γ
local notation "π₁" => OrbitSurface.projection Δ


open Set Metric Developing
namespace CuspLoop


theorem horoline (c : ParabolicCuspClass Γ) {r : ℝ} (hr : 0 < r) (z : ℍ)
    (hz : z ∈ displacementRegion (cuspClassPrimitive Γ c).val r) :
    ∃ u : ℝ → ℍ, Continuous u ∧ u 0 = z ∧
      u (cuspClassShift Γ c) = (cuspClassPrimitive Γ c).val • z ∧
      ∀ t, u t ∈ displacementRegion (cuspClassPrimitive Γ c).val r := by
  let P := cuspClassFrame Γ c
  let q := cuspClassShift Γ c
  let a := (cuspClassPrimitive Γ c).val
  rw [displacementRegion_horoball P a q r hr (cuspClassFrame_form Γ c)] at hz ⊢
  obtain ⟨w,hw,rfl⟩ := hz
  refine ⟨fun t => P • (t +ᵥ w),?_,by simp,?_,?_⟩
  · apply (isometry_smul ℍ P).continuous.comp
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    simp only [Function.comp_def,UpperHalfPlane.coe_vadd]
    fun_prop
  · symm
    change (a : SL₂) • (P • w) = _
    simpa using framed_parabolic_zpow P a q (cuspClassFrame_form Γ c) (1 : ℤ) w
  intro t
  exact ⟨t +ᵥ w,by simpa [horoball] using hw,rfl⟩

theorem transport (H : ℍ ≃ₜ ℍ) (f : FilledPoint Γ ≃ₜ FilledPoint Δ)
    (h : ∀ z, f (oldPoint Γ (π₀ z)) = oldPoint Δ (π₁ (H z)))
    (hc : ∀ c, ∃ d, f (newPoint Γ c) = newPoint Δ d) :
    ContractsEnds H Γ := by
  intro c ε he
  obtain ⟨d,hd⟩ := hc c
  let r := min ε (fillCut / 2)
  have hr : 0 < r := lt_min he (half_pos fillCut_pos)
  have hs : r < fillCut := (min_le_right _ _).trans_lt (half_lt_self fillCut_pos)
  let U := oldPoint Δ '' cuspClassRegionAt Δ r d ∪ {newPoint Δ d}
  have hu : U ∈ 𝓝 (f (newPoint Γ c)) := by
    rw [hd]
    exact (tail_basis Δ d U).mpr ⟨r,hr,hs,Subset.rfl⟩
  obtain ⟨δ,hδ,_,hv⟩ := (tail_basis Γ c _).mp (f.continuous.continuousAt.preimage_mem_nhds hu)
  rw [cuspClassRegionAt_representative] at hv
  let b := cuspClassPrimitive Δ d
  have ht (z : ℍ) (hz : z ∈ displacementRegion (cuspClassPrimitive Γ c).val δ) :
      π₁ (H z) ∈ cuspRegion Δ r b.val := by
    have h₁ : f (oldPoint Γ (π₀ z)) ∈ U := hv (Or.inl ⟨_,⟨z,hz,rfl⟩,rfl⟩)
    rw [h] at h₁
    rcases h₁ with ⟨p,hp,hp'⟩ | h₁
    · obtain rfl := (oldPoint_isOpenEmbedding Δ).injective hp'
      rw [cuspClassRegionAt_representative] at hp
      exact hp
    exact (Sum.inl_ne_inr (mem_singleton_iff.mp h₁)).elim
  refine ⟨δ,hδ,?_⟩
  intro z hz
  obtain ⟨u,hu',h₀,h₁,hu''⟩ := horoline Γ c hδ z hz
  obtain ⟨y,hy,hy'⟩ := ht z hz
  obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Δ (H z) y).mp hy'.symm
  let G := H.trans (Homeomorph.smul (a : SL₂))
  have hf (w) : π₁ (G w) = π₁ (H w) := OrbitSurface.projection_smul Δ a _
  have hi (z w) : π₁ (G z) = π₁ (G w) ↔ π₀ z = π₀ w := by
    rw [hf,hf,← (oldPoint_isOpenEmbedding Δ).injective.eq_iff,← h,← h,f.injective.eq_iff,
      (oldPoint_isOpenEmbedding Γ).injective.eq_iff]
  have hy'' : G z ∈ displacementRegion b.val r := by
    change a • H z ∈ _
    rwa [ha]
  have hg := stay Δ b (hs.le.trans fillCut_small) (G ∘ u)
    (G.continuous.comp hu') (fun t => by rw [Function.comp_apply,hf]; exact ht _ (hu'' t))
    (by rw [Function.comp_apply,h₀]; exact hy'') (cuspClassShift Γ c)
  rw [Function.comp_apply,h₁] at hg
  have hh := displacement_transport Γ Δ G hi (cuspClassPrimitive Γ c) b
    (hs.le.trans fillCut_small) z hy'' hg
  change dist ((a : SL₂) • H z) ((a : SL₂) • H _) < _ at hh
  rw [(isometry_smul ℍ (a : SL₂)).dist_eq] at hh
  exact hh.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))

end CuspLoop
end Filling
end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
