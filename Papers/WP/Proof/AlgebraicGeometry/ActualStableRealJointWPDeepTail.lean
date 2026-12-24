import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMarkedModuli
import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.ActualDepthDisks
import Mathlib.Analysis.Complex.RemovableSingularity

/-! A neighbourhood basis at a filled cusp in terms of actual displacement regions. -/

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

open Metric Set WP.V5.Local.ConformalWitness.FiniteCuspCap
theorem radius_tendsto :
    Tendsto cuspDiskRadius (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hs : Tendsto Real.sinh (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, eventually_mem_nhdsWithin.mono (fun x hx => Real.sinh_pos_iff.mpr hx)⟩
    have h : Tendsto Real.sinh (𝓝[>] (0 : ℝ)) (𝓝 (Real.sinh 0)) :=
      Real.continuous_sinh.continuousAt.continuousWithinAt
    simpa only [Real.sinh_zero] using h
  have ht := (tendsto_inv_nhdsGT_zero.comp hs).const_mul_atTop_of_neg
    (neg_lt_zero.mpr Real.pi_pos)
  change Tendsto (fun e : ℝ => Real.exp (-Real.pi / Real.sinh e)) (𝓝[>] 0) (𝓝 0)
  simpa only [div_eq_mul_inv, Function.comp_def] using Real.tendsto_exp_atBot.comp ht

theorem exists_depth (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < fillCut ∧ cuspDiskRadius d < ε := by
  have hE : ∀ᶠ d in 𝓝[>] (0 : ℝ), cuspDiskRadius d < ε :=
    radius_tendsto.eventually (eventually_lt_nhds hε)
  have hCut : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < fillCut :=
    nhdsWithin_le_nhds (eventually_lt_nhds fillCut_pos)
  exact (eventually_mem_nhdsWithin.and (hCut.and hE)).exists


theorem centre_deep_range (c : ParabolicCuspClass Γ)
    (d : ℝ) (hd : 0 < d) (hdfill : d < fillCut) :
    centerChart Γ c '' {s : FillDisk | ‖s.val‖ < cuspDiskRadius d} =
      oldPoint Γ '' cuspClassRegionAt Γ d c ∪ {newPoint Γ c} := by
  have hr := (cuspDiskRadius_strictMono hd hdfill)
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    by_cases hzero : s.val = 0
    · exact Or.inr (by simp [centerChart, hzero])
    · left
      let v : PuncturedDisk (cuspDiskRadius d) := ⟨s.val, hzero, hs⟩
      refine ⟨classDiskMap Γ d hd c v, ?_, ?_⟩
      · rw [← range_classDiskMap Γ d hd c]
        exact mem_range_self v
      · simp only [centerChart, hzero, ↓reduceDIte]
        exact congrArg (oldPoint Γ) (classDiskMap_depth_compatible Γ d fillCut hd fillCut_pos c
          s.val v.property ⟨hzero, s.property⟩)
  · rintro (⟨q, hq, rfl⟩ | hq)
    · rw [← range_classDiskMap Γ d hd c] at hq
      obtain ⟨w, rfl⟩ := hq
      let s : FillDisk := ⟨w.val, w.property.2.trans hr⟩
      refine ⟨s, w.property.2, ?_⟩
      have hs : s.val ≠ 0 := w.property.1
      simp only [centerChart, hs, ↓reduceDIte]
      exact congrArg (oldPoint Γ) (classDiskMap_depth_compatible Γ fillCut d fillCut_pos hd c
        w.val ⟨hs, s.property⟩ w.property)
    · rw [mem_singleton_iff.mp hq]
      refine ⟨⟨0, by simpa only [norm_zero] using cuspDiskRadius_pos fillCut⟩, ?_,
        by simp [centerChart]⟩
      change ‖(0 : ℂ)‖ < cuspDiskRadius d
      simpa only [norm_zero] using cuspDiskRadius_pos d


theorem tail_basis (c : ParabolicCuspClass Γ) (U : Set (FilledPoint Γ)) :
    U ∈ 𝓝 (newPoint Γ c) ↔ ∃ d, 0 < d ∧ d < fillCut ∧
      oldPoint Γ '' cuspClassRegionAt Γ d c ∪ {newPoint Γ c} ⊆ U := by
  let o : FillDisk := ⟨0, by simpa only [norm_zero] using cuspDiskRadius_pos fillCut⟩
  have ho : centerChart Γ c o = newPoint Γ c := by simp [o, centerChart]
  have ht : 𝓝 (newPoint Γ c) = map (centerChart Γ c) (𝓝 o) :=
    ho ▸ ((centerChart_isOpenEmbedding Γ c).map_nhds_eq o).symm
  rw [ht, mem_map, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨d, hd, hdf, hd'⟩ := exists_depth r hr
    refine ⟨d, hd, hdf, ?_⟩
    rw [← centre_deep_range Γ c d hd hdf]
    rintro _ ⟨z, hz, rfl⟩
    exact h (show dist z.val (0 : ℂ) < r by rw [dist_zero_right]; exact lt_trans hz hd')
  · rintro ⟨d, hd, hdf, h⟩
    rw [← centre_deep_range Γ c d hd hdf] at h
    refine ⟨cuspDiskRadius d, cuspDiskRadius_pos d, fun z hz => ?_⟩
    change dist z.val (0 : ℂ) < cuspDiskRadius d at hz
    rw [dist_zero_right] at hz
    exact h ⟨z, hz, rfl⟩

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
