import Papers.WP.Proof.Topology.RelativeDiskGermChange
import Papers.WP.Proof.Topology.PlanarChartDisk
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SurfaceMarkedPointMotion

/-! Choose between the two original reflected chart germs, then make one
agree precisely with the prescribed open partial homeomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Metric
open scoped Topology

namespace WP.Topology.RelativeHomeomorphGerm

open PlanarDiskCollarGerm RelativeDiskGermChange PlanarChartDisk
open SurfaceMarkedPointMotion (exists_chart_supported_homeomorph)
open WP.External.ShortComplementaryRegionGeometry (ClosedDisk)

theorem reflectedAtPhase_involutive (a : ℝ) : Involutive (reflectedAtPhase a) :=
  (reflectedAtPhase a).symm_apply_apply

theorem reflectedAtPhase_norm (a : ℝ) (z : ℂ) : ‖reflectedAtPhase a z‖ = ‖z‖ := by
  simpa [signMap,show ¬(-1 : ℤ) = 1 by norm_num] using signMap_norm (-1) a z

theorem reflectedAtPhase_zero (a : ℝ) : reflectedAtPhase a 0 = 0 :=
  norm_eq_zero.mp (by rw [reflectedAtPhase_norm,norm_zero])

/-- If two original global maps have opposite chart germs differing by
the stated reflection, a compactly supported change of one realizes
the requested original local map exactly. -/
theorem exists_compact_change_matching_local_chart {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y]
    (p : OpenPartialHomeomorph ℂ X) (h0 h1 : X ≃ₜ Y)
    (l : OpenPartialHomeomorph X Y) (e : OpenPartialHomeomorph Y ℂ)
    (a : ℝ) (hp : 0 ∈ p.source) (hl : p 0 ∈ l.source)
    (he : l (p 0) ∈ e.source) (he0 : e (l (p 0)) = 0)
    (hAt : h0 (p 0) = l (p 0))
    (hRel : ∀ᶠ z in 𝓝 (0 : ℂ), h1 (p z) = h0 (p (reflectedAtPhase a z))) :
    ∃ (M : X ≃ₜ Y) (K : Set X), IsCompact K ∧
      (EqOn M h0 Kᶜ ∨ EqOn M h1 Kᶜ) ∧ (∀ᶠ z in 𝓝 (0 : ℂ), M (p z) = l (p z)) := by
  let P := p.trans (h0.toOpenPartialHomeomorph.trans e)
  let Q := p.trans (l.trans e)
  have hp0 : 0 ∈ P.source := by
    change 0 ∈ p.source ∧ p 0 ∈ univ ∧ h0 (p 0) ∈ e.source
    exact ⟨hp,mem_univ _,hAt.symm ▸ he⟩
  have hq0 : 0 ∈ Q.source := ⟨hp,hl,he⟩
  have hP0 : P 0 = 0 := (congrArg e hAt).trans he0
  have hQ0 : Q 0 = 0 := he0
  have heT : 0 ∈ e.target := he0 ▸ e.map_source he
  obtain ⟨c,hc,hCT⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds heT)
  let R := c/2
  have hR : 0 < R := by dsimp [R]; linarith
  have hRT : closedBall (0 : ℂ) R ⊆ e.target :=
    (closedBall_subset_ball (by dsimp [R]; linarith)).trans hCT
  have hPm : ∀ᶠ z in 𝓝 (0 : ℂ), P z ∈ ball 0 R :=
    (P.continuousAt hp0).eventually (hP0.symm ▸ isOpen_ball.mem_nhds (mem_ball_self hR))
  have hQm : ∀ᶠ z in 𝓝 (0 : ℂ), Q z ∈ ball 0 R :=
    (Q.continuousAt hq0).eventually (hQ0.symm ▸ isOpen_ball.mem_nhds (mem_ball_self hR))
  obtain ⟨d,hd,hSmall⟩ := Metric.mem_nhds_iff.mp (show
      {z : ℂ | z ∈ P.source ∧ z ∈ Q.source ∧ P z ∈ ball 0 R ∧ Q z ∈ ball 0 R} ∈ 𝓝 0 from by
    filter_upwards [P.open_source.mem_nhds hp0,Q.open_source.mem_nhds hq0,hPm,hQm] with z hzP hzQ hP hQ
    exact ⟨hzP,hzQ,hP,hQ⟩)
  let r := d/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hsmall : closedBall (0 : ℂ) r ⊆ ball 0 d :=
    closedBall_subset_ball (by dsimp [r]; linarith)
  have hPS : closedBall (0 : ℂ) r ⊆ P.source := fun _ hz => (hSmall (hsmall hz)).1
  have hQS : closedBall (0 : ℂ) r ⊆ Q.source := fun _ hz => (hSmall (hsmall hz)).2.1
  let o := chartDisk (U := univ) isOpen_univ (fun x : (univ : Set ℂ) => x.val)
    isOpen_univ.isOpenEmbedding_subtypeVal R hR (subset_univ _)
  let D := chartDisk P.open_source (fun x : P.source => P x.val) P.isOpenEmbedding_restrict r hr hPS
  let E := chartDisk Q.open_source (fun x : Q.source => Q x.val) Q.isOpenEmbedding_restrict r hr hQS
  have ho : range o.map = closedBall (0 : ℂ) R := chartDisk_identity_range R hR
  have hD : range D.map ⊆ interior (range o.map) := by
    rw [ho,interior_closedBall _ hR.ne']
    rintro _ ⟨z,rfl⟩
    exact (hSmall (hsmall (diskScale_mem_closedBall r hr z))).2.2.1
  have hE : range E.map ⊆ interior (range o.map) := by
    rw [ho,interior_closedBall _ hR.ne']
    rintro _ ⟨z,rfl⟩
    exact (hSmall (hsmall (diskScale_mem_closedBall r hr z))).2.2.2
  obtain ⟨G,s,hs,hG,hLocal⟩ := relative_disk_germ D E o hD hE a
  have hFix : EqOn G id (closedBall (0 : ℂ) R)ᶜ := by
    apply hG.mono
    rw [ho]
    exact compl_subset_compl.mpr interior_subset
  obtain ⟨W,hW,hWChart⟩ := exists_chart_supported_homeomorph e G _
    (isCompact_closedBall (0 : ℂ) R) hRT hFix
  let C := e.symm '' closedBall (0 : ℂ) R
  have hC : IsCompact C := (isCompact_closedBall (0 : ℂ) R).image_of_continuousOn
    (e.continuousOn_symm.mono hRT)
  have hm (z : ClosedDisk) (hz : ‖z.val‖ ≤ 1/2) :
      W (h0 (p (r • z.val))) = l (p (r • signMap s a z.val)) := by
    have hzP := hPS (diskScale_mem_closedBall r hr z)
    have hEsource : h0 (p (r • z.val)) ∈ e.source := hzP.2.2
    rw [hWChart _ hEsource]
    have hloc := hLocal z hz
    change G (e (h0 (p (r • z.val)))) = e (l (p (r • signMap s a z.val))) at hloc
    rw [hloc]
    have hq : r • signMap s a z.val ∈ Q.source := hQS
      (diskScale_mem_closedBall r hr ⟨signMap s a z.val,by
        change dist (signMap s a z.val) 0 ≤ 1
        rw [dist_zero_right,signMap_norm]
        exact (le_trans hz (by norm_num))⟩)
    exact e.left_inv hq.2.2
  have hNear : ∀ᶠ z in 𝓝 (0 : ℂ), W (h0 (p z)) = l (p (signMap s a z)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (show 0 < r/2 by positivity))] with z hz
    have hNorm : ‖r⁻¹ • z‖ ≤ 1/2 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul,div_le_iff₀ hr]
      have h := mem_ball_zero_iff.mp hz
      linarith
    let v : ClosedDisk := ⟨r⁻¹ • z,by
      change dist (r⁻¹ • z) 0 ≤ 1
      rw [dist_zero_right]
      exact hNorm.trans (by norm_num)⟩
    have hc := hm v hNorm
    have hScal : r • v.val = z := smul_inv_smul₀ hr.ne' z
    rwa [← signMap_smul,hScal] at hc
  rcases hs with hs | hs
  · refine ⟨h0.trans W,h0.symm '' C,hC.image h0.symm.continuous,Or.inl ?_,?_⟩
    · intro x hx
      exact hW (show h0 x ∉ C from fun h => hx ⟨h0 x,h,h0.symm_apply_apply x⟩)
    · simpa [hs,signMap] using hNear
  · refine ⟨h1.trans W,h1.symm '' C,hC.image h1.symm.continuous,Or.inr ?_,?_⟩
    · intro x hx
      exact hW (show h1 x ∉ C from fun h => hx ⟨h1 x,h,h1.symm_apply_apply x⟩)
    · have hN : ∀ᶠ z in 𝓝 (0 : ℂ), W (h0 (p z)) = l (p (reflectedAtPhase a z)) := by
        simpa [hs,signMap] using hNear
      have hAtZero : Tendsto (reflectedAtPhase a) (𝓝 0) (𝓝 0) := by
        have h := (reflectedAtPhase a).continuous.continuousAt (x := (0 : ℂ))
        change Tendsto (reflectedAtPhase a) (𝓝 0) (𝓝 (reflectedAtPhase a 0)) at h
        rwa [reflectedAtPhase_zero] at h
      filter_upwards [hRel,hAtZero.eventually hN] with z hz hhz
      change W (h1 (p z)) = _
      rw [hz,hhz,reflectedAtPhase_involutive]

end WP.Topology.RelativeHomeomorphGerm
