import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianDegree

/-! Correct a plane map at the origin up to a possible reflection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open WP.Topology.PlanarDiskCollarGerm WP.Topology.RelativeDiskGermChange WP.Topology.PlanarChartDisk

theorem correct_zero (H : ℂ ≃ₜ ℂ) (h : H 0 = 0) {R : ℝ} (hR : 0 < R) :
    ∃ G : ℂ ≃ₜ ℂ, EqOn G id (ball 0 R)ᶜ ∧
      ((∀ᶠ z in 𝓝 (0 : ℂ), G (H z) = z) ∨
       (∀ᶠ z in 𝓝 (0 : ℂ), G (H z) = conj z)) := by
  have hmem : ∀ᶠ z in 𝓝 (0 : ℂ), H z ∈ ball 0 R ∧ z ∈ ball 0 R := by
    have h₀ := isOpen_ball.mem_nhds (mem_ball_self (x := (0:ℂ)) hR)
    exact ((H.continuous.continuousAt (x := 0)).eventually (h.symm ▸ h₀)).and h₀
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.eventually_iff.mp hmem
  let O := chartDisk (U := univ) isOpen_univ (fun x : (univ : Set ℂ) => x.val)
    isOpen_univ.isOpenEmbedding_subtypeVal R hR (subset_univ _)
  let E := chartDisk (U := univ) isOpen_univ (fun x : (univ : Set ℂ) => x.val)
    isOpen_univ.isOpenEmbedding_subtypeVal r hr (subset_univ _)
  let D := chartDisk (U := univ) isOpen_univ (fun x : (univ : Set ℂ) => H x.val)
    (H.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) r hr (subset_univ _)
  have ho : interior (range O.map) = ball 0 R := by
    rw [show range O.map = closedBall (0 : ℂ) R from chartDisk_identity_range R hR,
      interior_closedBall _ hR.ne']
  have hD : range D.map ⊆ interior (range O.map) := by
    rw [ho]
    rintro _ ⟨z, rfl⟩
    exact (hs (diskScale_mem_closedBall r hr z)).1
  have hE : range E.map ⊆ interior (range O.map) := by
    rw [ho]
    rintro _ ⟨z, rfl⟩
    exact (hs (diskScale_mem_closedBall r hr z)).2
  obtain ⟨G,s,hsign,hG,hL⟩ := relative_disk_germ D E O hD hE 0
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), G (H z) = signMap s 0 z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (show 0 < r/2 by positivity))] with z hz
    have hn : ‖r⁻¹ • z‖ ≤ 1/2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul, div_le_iff₀ hr]
      linarith [mem_ball_zero_iff.mp hz]
    let v : WP.External.ShortComplementaryRegionGeometry.ClosedDisk := ⟨r⁻¹ • z, by
      change dist (r⁻¹ • z) 0 ≤ 1
      rw [dist_zero_right]
      exact hn.trans (by norm_num)⟩
    have hv : r • v.val = z := smul_inv_smul₀ hr.ne' z
    have hl := hL v hn
    change G (H (r • v.val)) = r • signMap s 0 v.val at hl
    rwa [← signMap_smul, hv] at hl
  rw [ho] at hG
  refine ⟨G,hG,?_⟩
  rcases hsign with hsign | hsign
  · exact Or.inl (by simpa [hsign,signMap] using hnear)
  · right
    filter_upwards [hnear] with z hz
    rw [hz, signMap, ite_eq_right (show s ≠ 1 by omega)]
    change (AddCircle.toCircle ((0:ℝ) : UnitAddCircle) : ℂ) * conj z = _
    simp

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
