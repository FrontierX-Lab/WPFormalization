import Papers.WP.Proof.Geometry.ActualCuspAmbientCoordinates
import Vendor.RiemannMapping.Biholomorphic

/-!
The Riemann map of an open Jordan disk in the upper half plane gives a
smooth chart on its image under the original injective orbit projection.
-/

noncomputable section

open Set Filter Metric
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff

namespace WP.Geometry.HyperbolicModel.OrbitSurface

open WP.Geometry.HyperbolicCusps (real_contMDiffAt_of_complex)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A simply connected open sheet projects to a smooth disk chart in the
existing quotient atlas. Its domain is exactly the projected sheet. -/
theorem exists_smooth_unit_disk_chart_of_injOn_projection
    (Ω : Set ℍ) (hΩ : IsOpen Ω) (hΩsc : IsSimplyConnected Ω)
    (hInj : InjOn (projection Γ) Ω) :
    ∃ e : OpenPartialHomeomorph (OrbitSurface Γ) ℂ,
      e.source = projection Γ '' Ω ∧
      e.target = ball (0 : ℂ) 1 ∧
      (∀ q ∈ e.source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) e q) ∧
      ∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) e.symm z := by
  let U : Set ℂ := ((↑) : ℍ → ℂ) '' Ω
  let c := UpperHalfPlane.ofComplex.symm.restrOpen Ω hΩ
  have hcSource : c.source = Ω := by
    change univ ∩ Ω = Ω
    exact univ_inter _
  have hcMap : (c : ℍ → ℂ) = ((↑) : ℍ → ℂ) := rfl
  have hcInverse : (c.symm : ℂ → ℍ) = UpperHalfPlane.ofComplex := rfl
  have hcTarget : c.target = U := by rw [← c.image_source_eq_target, hcSource, hcMap]
  have hU : IsOpen U := hcTarget ▸ c.open_target
  have hUsc : IsSimplyConnected U := by
    rw [← hcTarget]
    exact c.toHomeomorphSourceTarget.toHomotopyEquiv.simplyConnectedSpace_iff.mp
      (hcSource.symm ▸ hΩsc)
  have hUne : U.Nonempty := hΩsc.nonempty.image _
  have hUproper : U ≠ univ := by
    intro hEq
    obtain ⟨z, _, hz⟩ := (show (0 : ℂ) ∈ U from hEq.symm ▸ mem_univ _)
    exact z.im_pos.ne' (by rw [← UpperHalfPlane.coe_im, hz, Complex.zero_im])
  obtain ⟨F, hFsource, hFtarget, hF, hFinv, _, _⟩ :=
    OAI.StrictHotSpots.Riemann.exists_disk_biholomorphism hU hUsc hUne hUproper
  let π := projection Γ
  let p := OpenPartialHomeomorph.ofContinuousOpen (hInj.toPartialEquiv π Ω)
    (continuous_projection Γ).continuousOn (isOpenQuotientMap_projection Γ).isOpenMap hΩ
  have hpSource : p.source = Ω := rfl
  have hpTarget : p.target = π '' Ω := rfl
  have hpMap : (p : ℍ → OrbitSurface Γ) = π := rfl
  let q := p.symm.trans' c (hpSource.trans hcSource.symm)
  have hqSource : q.source = π '' Ω := hpTarget
  have hqTarget : q.target = U := hcTarget
  let e := q.trans' F.symm (hqTarget.trans hFtarget.symm)
  have hpInv {x : OrbitSurface Γ} (hx : x ∈ p.target) :
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) p.symm x := by
    let w := p.symm x
    have hw : w ∈ Ω := p.map_target hx
    have hπw : π w = x := p.right_inv hx
    let l := localInverse Γ w
    let cov := (projection_isCoveringMap Γ).isLocalHomeomorph
    have hlSource : x ∈ l.source := by
      rw [← hπw]
      exact cov.apply_self_mem_localInverseAt_source (x := w)
    have hlw : l x = w := by
      rw [← hπw]
      exact cov.localInverseAt_apply_self (x := w)
    have hIn : ∀ᶠ y in 𝓝 x, l y ∈ Ω :=
      (l.continuousAt hlSource) (hΩ.mem_nhds (hlw.symm ▸ hw))
    have hlSmooth : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) l x :=
      (real_contMDiffAt_of_complex (analyticAt_localInverse Γ w hlSource)).of_le le_top
    apply hlSmooth.congr_of_eventuallyEq
    filter_upwards [p.open_target.mem_nhds hx, l.open_source.mem_nhds hlSource, hIn]
      with y hy hly hlyΩ
    apply hInj (p.map_target hy) hlyΩ
    have hleft : π (p.symm y) = y := p.right_inv hy
    have hright : l.symm (l y) = y := l.left_inv hly
    exact hleft.trans (by simpa only [l, localInverse_symm] using hright.symm)
  have hcSmooth (w : ℍ) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) c w := by
    rw [hcMap]
    exact (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiff_coe w)).of_le le_top
  have hcInvSmooth {z : ℂ} (hz : z ∈ U) :
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) c.symm z := by
    rw [hcInverse]
    obtain ⟨w, _, rfl⟩ := hz
    exact (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiffAt_ofComplex w.im_pos)).of_le le_top
  have hpSmooth (w : ℍ) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) p w := by
    rw [hpMap]
    exact (real_contMDiffAt_of_complex (analytic_projection Γ w)).of_le le_top
  have hFs : ContDiffOn ℝ ∞ F (ball (0 : ℂ) 1) :=
    (hF.contDiffOn isOpen_ball).restrict_scalars ℝ
  have hFsi : ContDiffOn ℝ ∞ F.symm U := (hFinv.contDiffOn hU).restrict_scalars ℝ
  refine ⟨e, hqSource, hFsource, ?_, ?_⟩
  · intro x hx
    have hxP : x ∈ p.target := hx
    have hqx : q x ∈ U := hqTarget ▸ q.map_source hx
    have hAt := ((hFsi _ hqx).contDiffAt (hU.mem_nhds hqx)).contMDiffAt
    exact hAt.comp x ((hcSmooth (p.symm x)).comp x (hpInv hxP))
  · intro z hz
    have hzB : z ∈ ball (0 : ℂ) 1 := hFsource ▸ hz
    have hFz : F z ∈ U := hFtarget ▸ F.map_source (hFsource.symm ▸ hzB)
    have hAt := ((hFs _ hzB).contDiffAt (isOpen_ball.mem_nhds hzB)).contMDiffAt
    exact ((hpSmooth (c.symm (F z))).comp (F z) (hcInvSmooth hFz)).comp z hAt

end WP.Geometry.HyperbolicModel.OrbitSurface
