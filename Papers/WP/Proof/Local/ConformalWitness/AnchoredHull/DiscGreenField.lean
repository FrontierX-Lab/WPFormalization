import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenOrbitalIdentity
import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.NativeComplex

/-! An actual conformal disk supplies a positive normalized harmonic pole
on the same original complete quotient, even after its cusp points are
deleted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Filter Metric InnerProductSpace IsManifold
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex

private theorem original_complex_hyperbolic_dist_bounds (a : ℍ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ w : ℍ in 𝓝 a,
      dist (w : ℂ) (a : ℂ) ≤ C * dist w a ∧
      dist w a ≤ D * dist (w : ℂ) (a : ℂ) := by
  let k (w : ℍ) := 2 * Real.sqrt (w.im * a.im)
  have hK : Continuous k := (Real.continuous_sqrt.comp
    (UpperHalfPlane.continuous_im.mul continuous_const)).const_mul 2
  have hk0 : k a = 2*a.im := by
    dsimp [k]
    rw [← sq,Real.sqrt_sq a.im_pos.le]
  have hKnear : ∀ᶠ w : ℍ in 𝓝 a, a.im < k w ∧ k w < 4*a.im := by
    apply hK.continuousAt.eventually (isOpen_Ioo.mem_nhds _)
    rw [hk0]
    exact ⟨by linarith only [a.im_pos],by linarith only [a.im_pos]⟩
  obtain ⟨A,hA,hS⟩ := (Real.hasDerivAt_sinh 0).isBigO_sub.exists_pos
  have hNear : Tendsto (fun w : ℍ => dist w a/2) (𝓝 a) (𝓝 0) := by
    have hD : ContinuousAt (fun w : ℍ => dist w a/2) a :=
      ((continuous_id.dist continuous_const : Continuous (fun w : ℍ => dist w a)).div_const 2).continuousAt
    have hT := hD.tendsto
    change Tendsto (fun w : ℍ => dist w a/2) (𝓝 a) (𝓝 (dist a a/2)) at hT
    simpa only [dist_self,zero_div] using hT
  refine ⟨2*a.im*A, 2/a.im, by positivity, by positivity,?_⟩
  filter_upwards [hKnear,hNear.eventually hS.bound] with w hw hSw
  have ht : 0 ≤ dist w a/2 := by positivity
  have hl := Real.self_le_sinh_iff.mpr ht
  have hn : 0 ≤ Real.sinh (dist w a/2) := ht.trans hl
  rw [Real.sinh_zero,sub_zero,sub_zero,Real.norm_of_nonneg hn,Real.norm_of_nonneg ht] at hSw
  have hk : 0 < k w := a.im_pos.trans hw.1
  have hDist : dist (w : ℂ) (a : ℂ) = k w * Real.sinh (dist w a/2) := by
    rw [UpperHalfPlane.sinh_half_dist,← show k w = _ from rfl,
      mul_div_cancel₀ _ hk.ne']
  constructor
  · rw [hDist]
    calc
      _ ≤ (4*a.im) * (A * (dist w a/2)) :=
        mul_le_mul hw.2.le hSw hn (by positivity)
      _ = (2*a.im*A) * dist w a := by ring
  · rw [hDist]
    have hBound : a.im * (dist w a/2) ≤ k w * Real.sinh (dist w a/2) :=
      mul_le_mul hw.1.le hl ht hk.le
    have h2 := mul_le_mul_of_nonneg_left hBound (show 0 ≤ 2/a.im by positivity)
    have he : (2/a.im) * (a.im * (dist w a/2)) = dist w a := by
      field_simp [a.im_pos.ne']
    rwa [he] at h2

private theorem local_log_remainder_of_comparable_distances
    (E F r d : ℝ) (hE : 0 < E) (hF : 0 < F) (hr : 0 < r) (hd : 0 < d)
    (hU : d ≤ E*r) (hL : r ≤ F*d) :
    |-(2*Real.pi)⁻¹ * Real.log (d/2) -
          (-(2*Real.pi)⁻¹ * Real.log r)| ≤
        (2*Real.pi)⁻¹ * (|Real.log (E/2)| + |Real.log (2*F)|) := by
  have hU' : d/2 ≤ (E/2)*r := by linarith only [hU]
  have hL' : (2*F)⁻¹*r ≤ d/2 := by
    rw [inv_mul_eq_div,div_le_iff₀ (show 0 < 2*F by positivity)]
    convert hL using 1
    ring
  have hLog1 := Real.log_le_log (show 0 < (2*F)⁻¹*r by positivity) hL'
  have hLog2 := Real.log_le_log (show 0 < d/2 by positivity) hU'
  rw [Real.log_mul (by positivity) hr.ne',Real.log_inv] at hLog1
  rw [Real.log_mul (by positivity) hr.ne'] at hLog2
  have hc : 0 ≤ (2*Real.pi)⁻¹ := by positivity
  rw [← mul_sub,abs_mul,abs_of_nonpos (neg_nonpos.mpr hc),neg_neg]
  apply mul_le_mul_of_nonneg_left _ hc
  apply abs_le.mpr
  have ha := le_abs_self (Real.log (E/2))
  have hb := le_abs_self (Real.log (2*F))
  have hna := abs_nonneg (Real.log (E/2))
  have hnb := abs_nonneg (Real.log (2*F))
  constructor
  · linarith only [hLog1,hb,hna]
  · linarith only [hLog2,ha,hnb]

/-- A conformal disk filling gives an explicit positive normalized pole
for every point of the actual original punctured quotient. -/
theorem actual_normalized_green_exists_of_filled_disk
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : OrbitSurface Γ)
    (hDisk : Nonempty (FilledPoint Γ ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ WP.V5.Local.unitDisc)) :
    ∃ u : OrbitSurface Γ → ℝ, (∀ q ≠ o, 0 ≤ u q) ∧
      (∀ w : ℍ, OrbitSurface.projection Γ w ≠ o →
        HarmonicAt (realComplexLift Γ u) (w : ℂ)) ∧
      (∃ C : ℝ, ∀ᶠ q in 𝓝[≠] o, |u q - actualGreenLogPole Γ o q| ≤ C) := by
  obtain ⟨e⟩ := hDisk
  let π := OrbitSurface.projection Γ
  let a := OrbitSurface.representative Γ o
  have ha : π a = o := OrbitSurface.representative_rightInverse Γ o
  let F (q : OrbitSurface Γ) : ℂ := (e (oldPoint Γ q)).val
  let u (q : OrbitSurface Γ) : ℝ := -(2*Real.pi)⁻¹ * Real.log (‖F q - F o‖/2)
  let f : ℂ → ℂ := F ∘ π ∘ UpperHalfPlane.ofComplex
  have hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ F :=
    contMDiff_subtype_val.comp (e.contMDiff.comp ((oldPoint_analytic Γ).of_le (by simp)))
  have hf (w : ℍ) : DifferentiableAt ℂ f (w : ℂ) := by
    have h := ((hF.comp ((OrbitSurface.analytic_projection Γ).of_le (by simp))) (UpperHalfPlane.ofComplex (w : ℂ))).comp
      (w : ℂ) (UpperHalfPlane.contMDiffAt_ofComplex w.im_pos)
    exact h.contDiffAt.differentiableAt (by simp)
  have hfEq (w : ℍ) : f (w : ℂ) = F (π w) := by
    unfold f
    rw [Function.comp_apply,Function.comp_apply,UpperHalfPlane.ofComplex_apply_of_im_pos w.im_pos]
  have hFInj : Function.Injective F :=
    Subtype.val_injective.comp (e.injective.comp (oldPoint_isOpenEmbedding Γ).injective)
  refine ⟨u,?_,?_,?_⟩
  · intro q hq
    have hFNorm (p : OrbitSurface Γ) : ‖F p‖ < 1 := by
      have h := (e (oldPoint Γ p)).property
      change dist (F p) (0 : ℂ) < 1 at h
      simpa only [dist_zero_right] using h
    have hNe : F q - F o ≠ 0 := sub_ne_zero.mpr fun he => hq (hFInj he)
    have hSmall : ‖F q - F o‖/2 < 1 := by
      have h := norm_sub_le (F q) (F o)
      linarith only [h,hFNorm q,hFNorm o]
    have hc : 0 ≤ (2*Real.pi)⁻¹ := by positivity
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc)
      (Real.log_nonpos (by positivity) hSmall.le)
  · intro w hw
    have hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im} := by
      intro z hz
      let x : ℍ := ⟨z,hz⟩
      exact (show DifferentiableAt ℂ f z from hf x).differentiableWithinAt
    have hOpen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hAf : AnalyticAt ℂ f (w : ℂ) := hd.analyticAt (hOpen.mem_nhds w.im_pos)
    have hA : AnalyticAt ℂ (fun z => (f z - F o)/(2 : ℂ)) (w : ℂ) :=
      (hAf.sub analyticAt_const).div_const
    have hN : (f (w : ℂ) - F o)/(2 : ℂ) ≠ 0 := by
      rw [hfEq]
      exact div_ne_zero (sub_ne_zero.mpr fun he => hw (hFInj he)) (by norm_num)
    apply (harmonicAt_congr_nhds ?_).mp ((hA.harmonicAt_log_norm hN).const_smul (c := -(2*Real.pi)⁻¹))
    change ∀ᶠ z : ℂ in 𝓝 (w : ℂ),
      -(2*Real.pi)⁻¹ * Real.log ‖(f z - F o)/(2 : ℂ)‖ = realComplexLift Γ u z
    rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq w,eventually_map]
    exact Eventually.of_forall fun z => by
      rw [hfEq,realComplexLift_projection,norm_div,Complex.norm_ofNat]
  · let H := oldFilledChart Γ o
    let p := e (oldPoint Γ o)
    let D := chartAt ℂ p
    let g : ℂ → ℂ := H ∘ e.symm ∘ D.symm
    have hDC (p' : WP.V5.Local.unitDisc) : D p' = p'.val := rfl
    have hpD : p ∈ D.source := mem_chart_source ℂ p
    have hDp : D p = F o := hDC p
    have hFoD : F o ∈ D.target := hDp ▸ D.map_source hpD
    have hDinv : D.symm (F o) = p := hDp ▸ D.left_inv hpD
    have hHp : e.symm p ∈ H.source := by
      dsimp [p]
      rw [e.symm_apply_apply]
      exact oldFilledChart_mem_source Γ o
    have hG : DifferentiableAt ℂ g (F o) := by
      have hD' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ D.symm (F o) :=
        contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hFoD
      have hH' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H (e.symm (D.symm (F o))) := by
        rw [hDinv]
        exact contMDiffAt_of_mem_maximalAtlas
          (StructureGroupoid.subset_maximalAtlas _ (Or.inl ⟨o,rfl⟩)) hHp
      have hE' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (e.symm ∘ D.symm) (F o) :=
        (e.symm.contMDiff (D.symm (F o))).comp (F o) hD'
      have hAll : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g (F o) := hH'.comp (F o) hE'
      exact hAll.contDiffAt.differentiableAt (by simp)
    let J := OrbitSurface.localInverse Γ a
    have haT : a ∈ J.target :=
      (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.self_mem_localInverseAt_target
    have hHval (q : OrbitSurface Γ) : H (oldPoint Γ q) = chartAt ℂ o q :=
      oldFilledChart_oldPoint Γ o q
    have hECont : ContinuousAt (fun w : ℍ => e (oldPoint Γ (π w))) a :=
      e.continuous.continuousAt.comp ((continuous_oldPoint Γ).continuousAt.comp
        (OrbitSurface.continuous_projection Γ).continuousAt)
    have hENear : ∀ᶠ w : ℍ in 𝓝 a, e (oldPoint Γ (π w)) ∈ D.source :=
      hECont.eventually (by
        change D.source ∈ 𝓝 (e (oldPoint Γ (π a)))
        rw [ha]
        exact D.open_source.mem_nhds hpD)
    have hGid : ∀ᶠ w : ℍ in 𝓝 a, g (F (π w)) = (w : ℂ) := by
      filter_upwards [J.open_target.mem_nhds haT,hENear] with w hw hp'
      have hE : D.symm (F (π w)) = e (oldPoint Γ (π w)) := by
        change D.symm (e (oldPoint Γ (π w))).val = _
        rw [← hDC]
        exact D.left_inv hp'
      change H (e.symm (D.symm (F (π w)))) = (w : ℂ)
      rw [hE,e.symm_apply_apply,hHval,OrbitSurface.chartAt_eq_localInverse]
      have hJw : J (π w) = w := by
        change J (OrbitSurface.projection Γ w) = w
        rw [← OrbitSurface.localInverse_symm Γ a]
        exact J.right_inv hw
      change chartAt ℂ a (J (π w)) = (w : ℂ)
      rw [hJw]
      rfl
    have hGo : g (F o) = (a : ℂ) := by
      have h : a ∈ {w : ℍ | g (F (π w)) = (w : ℂ)} := mem_of_mem_nhds hGid
      change g (F (π a)) = (a : ℂ) at h
      rwa [ha] at h
    obtain ⟨Cu,hCu,hCuB⟩ := (hf a).isBigO_sub.exists_pos
    obtain ⟨Cl,hCl,hClB⟩ := hG.isBigO_sub.exists_pos
    obtain ⟨A,B,hA,hB,hDist⟩ := original_complex_hyperbolic_dist_bounds a
    have hFC : ContinuousAt (F ∘ π) a :=
      (hF.continuous.continuousAt).comp (OrbitSurface.continuous_projection Γ).continuousAt
    have hClNear := hFC.tendsto.eventually (show ∀ᶠ v in 𝓝 (F (π a)),
      ‖g v - g (F o)‖ ≤ Cl * ‖v - F o‖ by rw [ha]; exact hClB.bound)
    have hCuNear := UpperHalfPlane.continuous_coe.continuousAt.tendsto (x := a) |>.eventually hCuB.bound
    obtain ⟨r,hr,hI⟩ := OrbitSurface.exists_ball_projection_isometry Γ a
    have hNear : ∀ᶠ w : ℍ in 𝓝 a,
        ‖F (π w) - F o‖ ≤ (Cu*A) * dist (π w) o ∧
        dist (π w) o ≤ (B*Cl) * ‖F (π w) - F o‖ := by
      filter_upwards [hCuNear,hClNear,hGid,hDist,ball_mem_nhds _ hr] with w hW hV hG' hD' hw
      have hEq : dist (π w) o = dist w a := by
        rw [← ha]
        exact hI.dist_eq ⟨w,hw⟩ ⟨a,mem_ball_self hr⟩
      change ‖f (w : ℂ) - f (a : ℂ)‖ ≤ Cu*‖(w : ℂ)-(a : ℂ)‖ at hW
      rw [hfEq,hfEq,ha,← dist_eq_norm (w : ℂ) (a : ℂ)] at hW
      change ‖g (F (π w)) - g (F o)‖ ≤ Cl*‖F (π w)-F o‖ at hV
      rw [hG',hGo,← dist_eq_norm] at hV
      rw [hEq]
      exact ⟨hW.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD'.1 hCu.le),
        hD'.2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hV hB.le)⟩
    have hPush := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.image_mem_nhds hNear
    rw [show OrbitSurface.projection Γ a = o from ha] at hPush
    refine ⟨(2*Real.pi)⁻¹ * (|Real.log ((Cu*A)/2)| + |Real.log (2*(B*Cl))|),?_⟩
    filter_upwards [nhdsWithin_le_nhds hPush,self_mem_nhdsWithin] with q hq hqo
    obtain ⟨w,hw,rfl⟩ := hq
    have hdpos : 0 < ‖F (π w) - F o‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun he => hqo (hFInj he))
    exact local_log_remainder_of_comparable_distances _ _ _ _ (by positivity) (by positivity)
      (dist_pos.mpr hqo) hdpos hw.1 hw.2

end WP.V5.Local.ConformalWitness.AnchoredHull
