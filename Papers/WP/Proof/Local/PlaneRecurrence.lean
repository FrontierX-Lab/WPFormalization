import Papers.WP.Proof.Local.BrownianSurvival
import Papers.WP.Proof.Local.PlaneReturnBarrier

/-! Recurrence for every solution of the native Brownian martingale problem
on the complete hyperbolic quotient when its actual filling is a plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric InnerProductSpace IsManifold MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff

namespace WP.V5.Local.ConformalWitness.AnchoredHull
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Geometry.ConformalNormal (euclideanLaplacian)
open WP.V5.Spectral.FilledCurvature (euclideanLaplacian_comp_analytic)

open BrownianEstimates

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "Q" => OrbitSurface Γ

private theorem plane_generator
    (e : FilledPoint Γ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) (Y : ℂ → ℝ)
    (hY : ∀ q : Q, ContDiffAt ℝ 2 Y (e (oldPoint Γ q))) :
    let h := Y ∘ e ∘ oldPoint Γ
    ∃ hh : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ h) (z : ℂ),
      ∀ o : Q, euclideanLaplacian Y (e (oldPoint Γ o)) < 0 →
        nativeBrownianGenerator Γ h hh o < 0 := by
  let π := OrbitSurface.projection Γ
  let F (q : OrbitSurface Γ) : ℂ := e (oldPoint Γ q)
  let f : ℂ → ℂ := F ∘ π ∘ UpperHalfPlane.ofComplex
  have hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ F :=
    e.contMDiff.comp ((oldPoint_analytic Γ).of_le (by simp))
  have hf (w : ℍ) : DifferentiableAt ℂ f (w : ℂ) := by
    have h := ((hF.comp ((OrbitSurface.analytic_projection Γ).of_le (by simp)))
      (UpperHalfPlane.ofComplex (w : ℂ))).comp
      (w : ℂ) (UpperHalfPlane.contMDiffAt_ofComplex w.im_pos)
    exact h.contDiffAt.differentiableAt (by simp)
  have hfEq (w : ℍ) : f (w : ℂ) = F (π w) := by
    unfold f
    rw [Function.comp_apply, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos w.im_pos]
  let h := Y ∘ F
  have hAf (w : ℍ) : AnalyticAt ℂ f (w : ℂ) := by
    have hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im} := fun z hz =>
      (hf ⟨z, hz⟩).differentiableWithinAt
    have hOpen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    exact hd.analyticAt (hOpen.mem_nhds w.im_pos)
  have hGerm (w : ℍ) : realComplexLift Γ h =ᶠ[𝓝 (w : ℂ)] Y ∘ f := by
    rw [Filter.EventuallyEq, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq w, eventually_map]
    exact Eventually.of_forall fun z => by
      rw [realComplexLift_projection, Function.comp_apply, hfEq]
      rfl
  have hy (w : ℍ) : ContDiffAt ℝ 2 Y (f (w : ℂ)) := by
    rw [hfEq]
    exact hY _
  have hh (w : ℍ) : ContDiffAt ℝ 2 (realComplexLift Γ h) (w : ℂ) :=
    ((hy w).comp _ ((hAf w).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq (hGerm w)
  refine ⟨hh, ?_⟩
  intro o hneg
  let a := OrbitSurface.representative Γ o
  have ha : π a = o := OrbitSurface.representative_rightInverse Γ o
  let H := oldFilledChart Γ o
  let p := e (oldPoint Γ o)
  let g : ℂ → ℂ := H ∘ e.symm
  have hHp : e.symm p ∈ H.source := by
    dsimp [p]
    rw [e.symm_apply_apply]
    exact oldFilledChart_mem_source Γ o
  have hG : DifferentiableAt ℂ g (F o) := by
    have hH' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H (e.symm (F o)) :=
      contMDiffAt_of_mem_maximalAtlas
        (StructureGroupoid.subset_maximalAtlas _ (Or.inl ⟨o, rfl⟩)) hHp
    have hAll : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g (F o) :=
      hH'.comp (F o) (e.symm.contMDiff (F o))
    exact hAll.contDiffAt.differentiableAt (by simp)
  let J := OrbitSurface.localInverse Γ a
  have haT : a ∈ J.target :=
    (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.self_mem_localInverseAt_target
  have hHval (q : OrbitSurface Γ) : H (oldPoint Γ q) = chartAt ℂ o q :=
    oldFilledChart_oldPoint Γ o q
  have hGid : ∀ᶠ w : ℍ in 𝓝 a, g (F (π w)) = (w : ℂ) := by
    filter_upwards [J.open_target.mem_nhds haT] with w hw
    change H (e.symm (e (oldPoint Γ (π w)))) = (w : ℂ)
    rw [e.symm_apply_apply, hHval, OrbitSurface.chartAt_eq_localInverse]
    have hJw : J (π w) = w := by
      change J (OrbitSurface.projection Γ w) = w
      rw [← OrbitSurface.localInverse_symm Γ a]
      exact J.right_inv hw
    change chartAt ℂ a (J (π w)) = (w : ℂ)
    rw [hJw]
    rfl
  have hid : g ∘ f =ᶠ[𝓝 (a : ℂ)] id := by
    rw [Filter.EventuallyEq, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq a, eventually_map]
    filter_upwards [hGid] with w hw
    simpa only [Function.comp_apply, hfEq, id_eq] using hw
  have hd : deriv f (a : ℂ) ≠ 0 := by
    have hdg : DifferentiableAt ℂ g (f (a : ℂ)) := by rwa [hfEq, ha]
    have hid' := hid.deriv_eq
    rw [deriv_comp _ hdg (hf a), deriv_id] at hid'
    intro hn
    rw [hn, mul_zero] at hid'
    exact zero_ne_one hid'
  change nativeBrownianGenerator Γ h hh o < 0
  rw [← ha, show π a = OrbitSurface.projection Γ a from rfl,
    nativeBrownianGenerator_projection, upstairsBrownianGenerator,
    brownian_laplacian_germ _ _ _ (hGerm a),
    euclideanLaplacian_comp_analytic Y f _ (hy a) (hAf a)]
  have hYa : euclideanLaplacian Y (f (a : ℂ)) < 0 := by
    rw [hfEq, ha]
    exact hneg
  have him := a.im_pos
  have hd' := norm_pos_iff.mpr hd
  apply mul_neg_of_pos_of_neg (by positivity)
  exact mul_neg_of_pos_of_neg (by positivity) hYa

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem compact_return_coefficient
    (L : Q → ℝ) (hL : Continuous L) {U K : Set Q} (hU : IsOpen U) (hK : IsCompact K)
    (hl : ∀ q ∉ U, L q < 0) : ∃ c : ℝ, 0 < c ∧ ∀ q ∈ K, q ∉ U → L q ≤ -c := by
  by_cases hn : (K ∩ Uᶜ).Nonempty
  · obtain ⟨x,hx,h⟩ := (hK.inter_right hU.isClosed_compl).exists_isMaxOn hn hL.continuousOn
    refine ⟨-L x, neg_pos.mpr (hl x hx.2), ?_⟩
    intro q hq hu
    rw [neg_neg]
    exact h ⟨hq, hu⟩
  · exact ⟨1,one_pos,fun q hq hu => False.elim (hn ⟨q,hq,hu⟩)⟩

private theorem to_return_barrier {U K : Set Q} (hU : IsOpen U) (hK : IsCompact K)
    (F : Q → ℝ) (hF : Continuous F) (h0 : ∀ q, 0 ≤ F q)
    (hf : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ F) (z : ℂ))
    (hl : ∀ q ∉ U, nativeBrownianGenerator Γ F hf q < 0)
    (hk : ∀ q ∉ U, F q < 1 → q ∈ K) :
    ∃ (g : Q → ℝ) (c : ℝ), Continuous g ∧ HasCompactSupport g ∧ (∀ q, 0 ≤ g q) ∧
      0 < c ∧ (∀ q ∉ U, nativeBrownianGenerator Γ F hf q ≤ -(c * g q)) ∧
      (∀ q ∉ U, 1 ≤ F q + g q) := by
  obtain ⟨v,hv,hs,_,hi,hvK⟩ := brownian_compact_test Γ K hK
  obtain ⟨c,hc,hd⟩ := compact_return_coefficient _
    (nativeBrownianGenerator_continuous Γ F hf) hU hK hl
  let g := fun q => v q * max (1 - F q) 0
  have hg (q) : 0 ≤ g q := mul_nonneg (hi q).1 (le_max_right _ _)
  have he (q : Q) (hu : q ∉ U) (hq : F q < 1) : g q = 1 - F q := by
    unfold g
    rw [(hvK q (hk q hu hq)).self_of_nhds, one_mul, max_eq_left (sub_nonneg.mpr hq.le)]
  refine ⟨g,c,hv.mul ((continuous_const.sub hF).max continuous_const),
    hs.mul_right,hg,hc,?_,?_⟩
  · intro q hu
    by_cases hq : F q < 1
    · rw [he q hu hq]
      apply (hd q (hk q hu hq) hu).trans
      exact neg_le_neg (mul_le_of_le_one_right hc.le (sub_le_self _ (h0 q)))
    · have hgz : g q = 0 := by
        unfold g
        rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hq)), mul_zero]
      rw [hgz,mul_zero,neg_zero]
      exact (hl q hu).le
  · intro q hu
    by_cases hq : F q < 1
    · rw [he q hu hq]
      linarith
    · exact (le_of_not_gt hq).trans (le_add_of_nonneg_right (hg q))

theorem return_barriers_of_plane
    (e : FilledPoint Γ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ)
    {U : Set Q} (hU : IsOpen U) (hne : U.Nonempty) : ReturnBarriers U := by
  let P := e '' AddedCenters Γ
  let φ := e ∘ oldPoint Γ
  have hPc : IsClosed P := e.toHomeomorph.isClosedMap _ (isClosed_addedCenters Γ)
  have hPd : IsDiscrete P :=
    (isDiscrete_iff_discreteTopology.mpr (discrete_addedCenters Γ)).image
      e.toHomeomorph.isEmbedding.isInducing
  have hOld (q : Q) : φ q ∉ P := by
    rintro ⟨p,hp,he⟩
    rw [show p = oldPoint Γ q from e.injective he, addedCenters_eq_compl_old] at hp
    exact hp ⟨q,rfl⟩
  have hEach (z : ℂ) (hz : z ∉ P) : ∃ q, φ q = z := by
    have hOldZ : e.symm z ∈ range (oldPoint Γ) := by
      by_contra hn
      apply hz
      refine ⟨e.symm z,?_ ,e.apply_symm_apply z⟩
      rw [addedCenters_eq_compl_old]
      exact hn
    obtain ⟨q,hq⟩ := hOldZ
    exact ⟨q,(congrArg e hq).trans (e.apply_symm_apply z)⟩
  have hφ : Topology.IsOpenEmbedding φ :=
    e.toHomeomorph.isOpenEmbedding.comp (oldPoint_isOpenEmbedding Γ)
  obtain ⟨o,ho⟩ := hne
  let a := φ o
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp (hφ.isOpenMap U hU) a (mem_image_of_mem φ ho)
  let r := d / 3
  have hr : 0 < r := by unfold r; positivity
  have haway (q : Q) (hq : q ∉ U) : 2 * r < dist (φ q) a := by
    by_contra! h
    obtain ⟨p,hp,hpq⟩ := hball (mem_ball.mpr (h.trans_lt (by unfold r; linarith)))
    exact hq ((hφ.injective hpq) ▸ hp)
  intro J hJ ε he
  have hj := (hJ.inter_right hU.isClosed_compl).image hφ.continuous
  obtain ⟨Y,T,hT,hTP,hy,hy0,hyL,hyk,hyj⟩ :=
    PlaneReturns.plane_barrier P hPc hPd a hr hj
      (by rintro _ ⟨q,hq,rfl⟩; exact ⟨hOld q,haway q hq.2⟩) he
  let K := φ ⁻¹' T
  have hK : IsCompact K := by
    apply hφ.isEmbedding.isCompact_iff.mpr
    rw [show φ '' K = T from image_preimage_eq_of_subset
      (fun z hz => hEach z (hTP hz))]
    exact hT
  let F := Y ∘ φ
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun q =>
    (hy _ (hOld q)).continuousAt.comp hφ.continuous.continuousAt
  have h0 (q) : 0 ≤ F q := hy0 _ (hOld q)
  obtain ⟨hf,hl⟩ := plane_generator e Y (fun q => hy _ (hOld q))
  obtain ⟨g,c,hg,hgs,hg0,hc,hd,hb⟩ := to_return_barrier hU hK F hF h0 hf
    (fun q hq => hl q (hyL _ (hOld q) (haway q hq)))
    (fun q hq hs => hyk _ (hOld q) (haway q hq) hs)
  exact ⟨F,g,c,hf,hF,h0,hg,hgs,hg0,hc,hd,hb,fun q hj hu =>
    hyj _ (mem_image_of_mem φ (show q ∈ J ∩ Uᶜ from ⟨hj,hu⟩))⟩

/-- No Green alternative or identification of clocks is required.
The punctures are exactly the added cusp centers in the native filling. -/
theorem actual_brownian_recurrent_of_filled_plane_direct
    (hplane : Nonempty (FilledPoint Γ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ))
    (B : NativeBrownianLaw Γ) : NativeBrownianRecurrent Γ B := by
  obtain ⟨e⟩ := hplane
  intro o U hU hne
  exact frequently_of_barriers B o hU (return_barriers_of_plane e hU hne)

end WP.V5.Local.ConformalWitness.AnchoredHull
