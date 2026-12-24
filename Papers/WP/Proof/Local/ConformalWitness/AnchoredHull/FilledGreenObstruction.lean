import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.PlanarGreenBarrier
import Papers.WP.Proof.Geometry.ActualSurfaceDirichlet.ActualQuotientGradient
import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.AnalyticAtlas
import Papers.WP.Proof.Local.V5Uniformization

/-! The actual old quotient and its added cusp centers are used in the
conformal Green obstruction. The old quotient atlas is the original one. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Metric InnerProductSpace IsManifold
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex

private theorem actual_old_chart_lift
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (p q : OrbitSurface Γ) (hq : q ∈ (chartAt ℂ p).source) :
    ∃ z : ℍ, OrbitSurface.projection Γ z = q ∧ (z : ℂ) = chartAt ℂ p q := by
  let a := OrbitSurface.representative Γ p
  let e := OrbitSurface.localInverse Γ a
  have hQ : q ∈ e.source := by
    rw [OrbitSurface.chartAt_eq_localInverse Γ p, OpenPartialHomeomorph.trans_source] at hq
    exact hq.1
  refine ⟨e q, ?_, ?_⟩
  · simpa only [e, OrbitSurface.localInverse_symm] using e.left_inv hQ
  · rw [OrbitSurface.chartAt_eq_localInverse Γ p]
    rfl

private theorem harmonic_in_actual_filled_plane_old_chart
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (e : FilledPoint Γ ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ ℂ)
    (o : OrbitSurface Γ) (u : OrbitSurface Γ → ℝ)
    (hu : ∀ z : ℍ, OrbitSurface.projection Γ z ≠ o →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (q : OrbitSurface Γ) (hq : q ≠ o) (z : ℂ) (hz : e.symm z = oldPoint Γ q) :
    HarmonicAt (u ∘ (oldInclusionPartial Γ).symm ∘ e.symm) z := by
  let h := oldFilledChart Γ q
  let W := e.symm ⁻¹' h.source
  let c := h ∘ e.symm
  let f := u ∘ (oldInclusionPartial Γ).symm ∘ e.symm
  let F := realComplexLift Γ u
  have hW : IsOpen W := h.open_source.preimage e.symm.continuous
  have hzW : z ∈ W := by
    change e.symm z ∈ h.source
    rw [hz]
    exact oldFilledChart_mem_source Γ q
  have hh : h ∈ atlas ℂ (FilledPoint Γ) := Or.inl ⟨q,rfl⟩
  have hDiff : DifferentiableOn ℂ c W := by
    intro w hw
    have hAt : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ h (e.symm w) :=
      contMDiffAt_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _ hh) hw
    exact (((hAt.comp w (e.symm.contMDiff w)).contDiffAt).differentiableAt (by simp)).differentiableWithinAt
  have hC := hDiff.analyticAt (hW.mem_nhds hzW)
  have hLift (w : ℂ) (hw : w ∈ W) :
      ∃ x : ℍ, OrbitSurface.projection Γ x = (oldInclusionPartial Γ).symm (e.symm w) ∧
        (x : ℂ) = c w := by
    have hSrc : (oldInclusionPartial Γ).symm (e.symm w) ∈ (chartAt ℂ q).source :=
      (show e.symm w ∈ h.source from hw).2
    exact actual_old_chart_lift Γ q _ hSrc
  obtain ⟨x,hx,hxz⟩ := hLift z hzW
  have hxq : OrbitSurface.projection Γ x = q := by
    rw [hx,hz,oldPartial_symm_oldPoint]
  have hHar : HarmonicAt F (c z) := by
    rw [← hxz]
    exact hu x (hxq.symm ▸ hq)
  have hEq : F ∘ c =ᶠ[𝓝 z] f := by
    filter_upwards [hW.mem_nhds hzW] with w hw
    obtain ⟨y,hy,hyw⟩ := hLift w hw
    change F (c w) = u ((oldInclusionPartial Γ).symm (e.symm w))
    rw [← hyw, ← hy]
    exact realComplexLift_projection Γ u y
  exact (harmonicAt_congr_nhds hEq).mp (harmonicAt_comp_analyticAt hHar hC)

/-- Original nonnegative Green fields with a pole exclude a conformal plane on this same
complex cusp filling. All punctures in the planar comparison are the
actual filled cusp centers. -/
theorem actual_filled_not_biholomorphic_plane_of_green
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : OrbitSurface Γ) (u : OrbitSurface Γ → ℝ)
    (hu : ∀ z : ℍ, OrbitSurface.projection Γ z ≠ o →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (hNonneg : ∀ q ≠ o, 0 ≤ u q) (hPole : Tendsto u (𝓝[≠] o) atTop) :
    ¬ Nonempty (FilledPoint Γ ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ ℂ) := by
  rintro ⟨e⟩
  let P := e '' AddedCenters Γ
  let f := u ∘ (oldInclusionPartial Γ).symm ∘ e.symm
  let F := e ∘ oldPoint Γ
  have hPc : IsClosed P := e.toHomeomorph.isClosedMap _ (isClosed_addedCenters Γ)
  have hPd : IsDiscrete P :=
    (isDiscrete_iff_discreteTopology.mpr (discrete_addedCenters Γ)).image
      e.toHomeomorph.isEmbedding.isInducing
  have hOld (q : OrbitSurface Γ) : F q ∉ P := by
    rintro ⟨p,hp,he⟩
    rw [show p = oldPoint Γ q from e.injective he, addedCenters_eq_compl_old] at hp
    exact hp ⟨q,rfl⟩
  have hEach (z : ℂ) (hz : z ∉ P) : ∃ q, F q = z := by
    have hOldZ : e.symm z ∈ range (oldPoint Γ) := by
      by_contra hn
      apply hz
      refine ⟨e.symm z,?_ ,e.apply_symm_apply z⟩
      rw [addedCenters_eq_compl_old]
      exact hn
    obtain ⟨q,hq⟩ := hOldZ
    exact ⟨q,(congrArg e hq).trans (e.apply_symm_apply z)⟩
  have hRead (q : OrbitSurface Γ) : f (F q) = u q := by
    change u ((oldInclusionPartial Γ).symm (e.symm (e (oldPoint Γ q)))) = u q
    rw [e.symm_apply_apply, oldPartial_symm_oldPoint]
  have hGrowth : Tendsto f (𝓝[≠] (F o)) atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    have hNear := hPole.eventually_gt_atTop b
    rw [eventually_nhdsWithin_iff] at hNear ⊢
    have hOpenMap : IsOpenMap F :=
      e.toHomeomorph.isOpenMap.comp (oldPoint_isOpenEmbedding Γ).isOpenMap
    have hN : F '' {q | q ≠ o → b < u q} ∈ 𝓝 (F o) := hOpenMap.image_mem_nhds hNear
    filter_upwards [hN] with z hz hz₀
    obtain ⟨q,hq,rfl⟩ := hz
    have hqo : q ≠ o := fun h => hz₀ (congrArg F h)
    rw [hRead]
    exact le_of_lt (hq hqo)
  apply no_nonnegative_harmonic_pole_on_punctured_plane P hPc hPd (F o) (hOld o)
    f ?_ ?_ hGrowth
  · intro z hz hzo
    obtain ⟨q,rfl⟩ := hEach z hz
    have hqo : q ≠ o := fun h => hzo (congrArg F h)
    exact harmonic_in_actual_filled_plane_old_chart Γ e o u hu q hqo _ (e.symm_apply_apply _)
  · intro z hz hzo
    obtain ⟨q,rfl⟩ := hEach z hz
    rw [hRead]
    exact hNonneg q fun h => hzo (congrArg F h)

/-- The disk conclusion for the actual original cusp filling, using
ordinary simply connected uniformization and the verified annulus comparison. -/
theorem actual_filled_biholomorphic_disc_of_green
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [SimplyConnectedSpace (FilledPoint Γ)] [NoncompactSpace (FilledPoint Γ)]
    (o : OrbitSurface Γ) (u : OrbitSurface Γ → ℝ)
    (hu : ∀ z : ℍ, OrbitSurface.projection Γ z ≠ o →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (hNonneg : ∀ q ≠ o, 0 ≤ u q) (hPole : Tendsto u (𝓝[≠] o) atTop) :
    Nonempty (FilledPoint Γ ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ WP.V5.Local.unitDisc) := by
  let : SecondCountableTopology (FilledPoint Γ) := filled_secondCountable Γ
  exact (WP.V5.Local.simply_connected_uniformization (FilledPoint Γ)).resolve_left
    (actual_filled_not_biholomorphic_plane_of_green Γ o u hu hNonneg hPole)

end WP.V5.Local.ConformalWitness.AnchoredHull
