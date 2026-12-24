import Papers.WP.Proof.Local.ConformalWitness.NativeBrownianCriterion
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue

/-! Bounds on first and second derivatives of a test after a deck transformation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology ContDiff Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

namespace BrownianEstimates

open ContinuousLinearMap

private theorem op_bound_comp {A : ℂ → ℂ →L[ℝ] ℝ} {D : ℂ → ℂ →L[ℝ] ℂ} {z : ℂ}
    (ha : DifferentiableAt ℝ A z) (hd : DifferentiableAt ℝ D z) :
    ‖fderiv ℝ (fun y => (A y).comp (D y)) z‖ ≤
      ‖A z‖ * ‖fderiv ℝ D z‖ + ‖fderiv ℝ A z‖ * ‖D z‖ := by
  rw [fderiv_clm_comp ha hd]
  apply opNorm_le_bound _ (by positivity)
  intro u
  change ‖(A z).comp (fderiv ℝ D z u) + (fderiv ℝ A z u).comp (D z)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  have h1 := (opNorm_comp_le (A z) (fderiv ℝ D z u)).trans
    (mul_le_mul_of_nonneg_left ((fderiv ℝ D z).le_opNorm u) (norm_nonneg _))
  have h2 := (opNorm_comp_le (fderiv ℝ A z u) (D z)).trans
    (mul_le_mul_of_nonneg_right ((fderiv ℝ A z).le_opNorm u) (norm_nonneg _))
  exact (add_le_add h1 h2).trans_eq (by ring)

private theorem norm_complex_linear_smul (a : ℂ) :
    ‖a • (1 : ℂ →L[ℝ] ℂ)‖ = ‖a‖ := by
  rw [norm_smul, norm_one, mul_one]

private theorem mobius_derivative_bounds (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (z : ℍ) :
    let m := moebiusComplex g
    z.im * ‖fderiv ℝ m (z : ℂ)‖ = (g • z).im ∧
    z.im ^ 2 * ‖fderiv ℝ (fderiv ℝ m) (z : ℂ)‖ ≤ 2 * (g • z).im := by
  let m := moebiusComplex g
  let d := UpperHalfPlane.denom g
  let a := ((g 1 0 : ℝ) : ℂ)
  let c := fun w : ℂ => (g.val.det : ℂ) / (d w) ^ 2
  have he (w : ℍ) : fderiv ℝ m (w : ℂ) = c w • (1 : ℂ →L[ℝ] ℂ) :=
    (UpperHalfPlane.hasStrictDerivAt_smul hg w).hasDerivAt.complexToReal_fderiv.fderiv
  have hscale : z.im * ‖c z‖ = (g • z).im := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    change z.im * ‖c z‖ = |g.val.det| * z.im / Complex.normSq (d z)
    simp only [c, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.normSq_eq_norm_sq]
    ring
  refine ⟨by rw [he, norm_complex_linear_smul, hscale], ?_⟩
  have hdn : d z ≠ 0 := UpperHalfPlane.denom_ne_zero g z
  have hcz : z.im * ‖a‖ ≤ ‖d z‖ := by
    have hi := Complex.abs_im_le_norm (d z)
    simpa [d, a, UpperHalfPlane.denom, Complex.mul_im, abs_mul, abs_of_pos z.im_pos,
      mul_comm z.im] using hi
  have hh : HasDerivAt d a (z : ℂ) := by
    simpa only [mul_one] using!
      (((hasDerivAt_id' (z : ℂ)).const_mul a).add_const ((g 1 1 : ℝ) : ℂ))
  let c' := (-2 : ℂ) * a / d z * c z
  have hc : HasDerivAt c c' (z : ℂ) := by
    convert (hasDerivAt_const (z : ℂ) (g.val.det : ℂ)).div (hh.pow 2)
      (pow_ne_zero 2 hdn) using 1
    unfold c' c
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hne : fderiv ℝ m =ᶠ[𝓝 (z : ℂ)] fun w => c w • (1 : ℂ →L[ℝ] ℂ) := by
    rw [Filter.EventuallyEq, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z, eventually_map]
    exact Eventually.of_forall he
  have hm : ‖fderiv ℝ (fderiv ℝ m) (z : ℂ)‖ ≤ ‖c'‖ := by
    rw [hne.fderiv_eq, (hc.complexToReal_fderiv.smul_const (1 : ℂ →L[ℝ] ℂ)).fderiv]
    apply opNorm_le_bound _ (norm_nonneg _)
    intro u
    change ‖(c' * u) • (1 : ℂ →L[ℝ] ℂ)‖ ≤ _
    rw [norm_complex_linear_smul, norm_mul]
  apply (mul_le_mul_of_nonneg_left hm (sq_nonneg z.im)).trans
  rw [← hscale]
  have ht : 0 < ‖d z‖ := norm_pos_iff.mpr hdn
  have hr : z.im * (‖a‖ / ‖d z‖) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ ht, one_mul]
    exact hcz
  have hzi := z.im_pos
  calc
    _ = 2 * (z.im * ‖c z‖) * (z.im * (‖a‖ / ‖d z‖)) := by
      simp only [c', norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hr

theorem deck_bound_derivatives (Γ : Subgroup SL(2, ℝ))
    (v : OrbitSurface Γ → ℝ)
    (hv : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ v) (z : ℂ)) (γ : Γ) (z : ℍ) :
    let f := realComplexLift Γ v
    let a := γ • z
    z.im * ‖fderiv ℝ f (z : ℂ)‖ ≤ a.im * ‖fderiv ℝ f (a : ℂ)‖ ∧
    z.im ^ 2 * ‖fderiv ℝ (fderiv ℝ f) (z : ℂ)‖ ≤
      2 * (a.im * ‖fderiv ℝ f (a : ℂ)‖) +
        a.im ^ 2 * ‖fderiv ℝ (fderiv ℝ f) (a : ℂ)‖ := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
  let m := moebiusComplex g
  let f := realComplexLift Γ v
  let a := γ • z
  have hg : 0 < g.val.det := by simp [g]
  have hm (w : ℍ) : ContDiffAt ℝ 2 m (w : ℂ) :=
    (UpperHalfPlane.analyticAt_smul hg w).contDiffAt.restrict_scalars ℝ
  have he (w : ℍ) : m w = ((γ • w : ℍ) : ℂ) := by
    unfold m moebiusComplex
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos w.im_pos]
    rfl
  let A := fun w => fderiv ℝ f (m w)
  let D := fderiv ℝ m
  have hd : fderiv ℝ f =ᶠ[𝓝 (z : ℂ)] fun w => (A w).comp (D w) := by
    have hh : f ∘ m =ᶠ[𝓝 (z : ℂ)] f := realComplexLift_deck_neighborhood Γ v γ z
    refine (hh.symm.fderiv (𝕜 := ℝ)).trans ?_
    rw [Filter.EventuallyEq, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z, eventually_map]
    refine Eventually.of_forall fun w => ?_
    apply fderiv_comp
    · rw [he]
      exact (hv (γ • w)).differentiableAt (by norm_num)
    · exact (hm w).differentiableAt (by norm_num)
  have ha : DifferentiableAt ℝ (fderiv ℝ f) (m z) := by
    rw [he]
    exact ((hv a).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hmd := (hm z).differentiableAt (by norm_num)
  have hA : DifferentiableAt ℝ A (z : ℂ) := ha.comp _ hmd
  have hD : DifferentiableAt ℝ D (z : ℂ) :=
    ((hm z).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA' : ‖fderiv ℝ A (z : ℂ)‖ ≤ ‖fderiv ℝ (fderiv ℝ f) (a : ℂ)‖ * ‖D z‖ := by
    change ‖fderiv ℝ (fderiv ℝ f ∘ m) (z : ℂ)‖ ≤ _
    rw [fderiv_comp _ ha hmd, he]
    exact opNorm_comp_le _ _
  have hAz : A z = fderiv ℝ f (a : ℂ) := by unfold A; rw [he]
  have hs : z.im * ‖D z‖ = a.im := (mobius_derivative_bounds g hg z).1
  have ht : z.im ^ 2 * ‖fderiv ℝ D (z : ℂ)‖ ≤ 2 * a.im :=
    (mobius_derivative_bounds g hg z).2
  constructor
  · change z.im * ‖fderiv ℝ f (z : ℂ)‖ ≤ a.im * ‖fderiv ℝ f (a : ℂ)‖
    rw [hd.self_of_nhds]
    change z.im * ‖(A z).comp (D z)‖ ≤ _
    rw [hAz, ← hs]
    exact (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) z.im_pos.le).trans_eq (by ring)
  · have h := op_bound_comp hA hD
    rw [hAz] at h
    have h' := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hA' (norm_nonneg _)))
    change z.im ^ 2 * ‖fderiv ℝ (fderiv ℝ f) (z : ℂ)‖ ≤ _
    rw [hd.fderiv_eq]
    apply (mul_le_mul_of_nonneg_left h' (sq_nonneg z.im)).trans
    have hi := mul_le_mul_of_nonneg_right ht (norm_nonneg (fderiv ℝ f (a : ℂ)))
    change _ ≤ 2 * (a.im * ‖fderiv ℝ f (a : ℂ)‖) +
      a.im ^ 2 * ‖fderiv ℝ (fderiv ℝ f) (a : ℂ)‖
    rw [← hs] at hi ⊢
    linear_combination hi

end BrownianEstimates
end WP.V5.Local.ConformalWitness.AnchoredHull

end

/-! Uniform Taylor estimates for the original test in relative upper
half-plane coordinates, including all points outside its support. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology ContDiff Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

open Metric

namespace BrownianEstimates

private theorem representative_compact (Γ : Subgroup SL(2, ℝ))
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K) :
    ∃ B : Set ℍ, IsCompact B ∧ ∀ z : ℍ, OrbitSurface.projection Γ z ∈ K →
      ∃ γ : Γ, γ • z ∈ B := by
  let E := CompactExhaustion.choice ℍ
  let U := fun n : ℕ => OrbitSurface.projection Γ '' interior (E n)
  have ho (n : ℕ) : IsOpen (U n) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ isOpen_interior
  have hc : K ⊆ ⋃ n, U n := by
    intro q _
    obtain ⟨w, rfl⟩ := OrbitSurface.projection_surjective Γ q
    obtain ⟨n, hn⟩ := E.exists_mem w
    exact mem_iUnion.mpr ⟨n + 1, w, E.subset_interior_succ _ hn, rfl⟩
  have hm : Monotone U := fun _ _ h => image_mono (interior_mono (E.subset h))
  obtain ⟨n, hn⟩ := hK.elim_directed_cover U ho hc hm.directed_le
  refine ⟨E n, E.isCompact n, fun z hz => ?_⟩
  obtain ⟨w, hw, he⟩ := hn hz
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp he.symm
  exact ⟨γ, hγ.symm ▸ interior_subset hw⟩

theorem uniform_derivatives (Γ : Subgroup SL(2, ℝ)) (v : OrbitSurface Γ → ℝ)
    (hv : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ v) (z : ℂ))
    (hs : HasCompactSupport v) :
    let f := realComplexLift Γ v
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, z.im * ‖fderiv ℝ f (z : ℂ)‖ ≤ C ∧
      z.im ^ 2 * ‖fderiv ℝ (fderiv ℝ f) (z : ℂ)‖ ≤ C := by
  let f := realComplexLift Γ v
  let d := fun z : ℍ => z.im * ‖fderiv ℝ f (z : ℂ)‖
  let e := fun z : ℍ => z.im ^ 2 * ‖fderiv ℝ (fderiv ℝ f) (z : ℂ)‖
  have hc (z : ℍ) : ContDiffAt ℝ 1 (fderiv ℝ f) (z : ℂ) :=
    (hv z).fderiv_right (by norm_num)
  have hd : Continuous d := by
    refine UpperHalfPlane.continuous_im.mul (Continuous.norm ?_)
    exact continuous_iff_continuousAt.mpr fun z =>
      (hc z).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  have he : Continuous e := by
    refine (UpperHalfPlane.continuous_im.pow 2).mul (Continuous.norm ?_)
    exact continuous_iff_continuousAt.mpr fun z =>
      ((hc z).fderiv_right (m := 0) (by norm_num)).continuousAt.comp
        UpperHalfPlane.continuous_coe.continuousAt
  obtain ⟨B, hB, hk⟩ := representative_compact Γ _ hs.isCompact
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn
    ((continuous_const.mul hd).add he).continuousOn (f := fun z => (2 : ℝ) * d z + e z)
  refine ⟨|C| + 1, by positivity, fun z => ?_⟩
  by_cases hz : OrbitSurface.projection Γ z ∈ tsupport v
  · obtain ⟨γ, hγ⟩ := hk z hz
    obtain ⟨h1, h2⟩ := deck_bound_derivatives Γ v hv γ z
    have h3 : 2 * d (γ • z) + e (γ • z) ≤ |C| :=
      (le_abs_self _).trans ((hC _ hγ).trans (le_abs_self _))
    have h4 : 0 ≤ d (γ • z) := mul_nonneg (γ • z).im_pos.le (norm_nonneg _)
    have h5 : 0 ≤ e (γ • z) := mul_nonneg (sq_nonneg _) (norm_nonneg _)
    exact ⟨h1.trans (show d (γ • z) ≤ |C| + 1 by linarith), h2.trans
      (show 2 * d (γ • z) + e (γ • z) ≤ |C| + 1 by linarith)⟩
  · have hzero : f =ᶠ[𝓝 (z : ℂ)] (fun _ => 0) := by
      rw [Filter.EventuallyEq, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z, eventually_map]
      have hn := (OrbitSurface.continuous_projection Γ).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hz)
      filter_upwards [hn] with w hw
      simpa only [f, realComplexLift_projection, Pi.zero_apply] using hw
    change z.im * ‖fderiv ℝ f (z : ℂ)‖ ≤ _ ∧ z.im ^ 2 * ‖fderiv ℝ (fderiv ℝ f) (z : ℂ)‖ ≤ _
    rw [hzero.fderiv_eq, (hzero.fderiv (𝕜 := ℝ)).fderiv_eq]
    simp only [fderiv_fun_const, fderiv_zero, Pi.zero_apply, norm_zero, mul_zero]
    constructor <;> positivity

private theorem local_remainder {f : ℂ → ℝ}
    (hf : ∀ z : ℍ, ContDiffAt ℝ 2 f (z : ℂ)) {C : ℝ} (hc : 0 < C)
    (h2 : ∀ z : ℍ, z.im ^ 2 * ‖fderiv ℝ (fderiv ℝ f) (z : ℂ)‖ ≤ C)
    (z w : ℍ) (hw : ‖(w : ℂ) - z‖ ≤ z.im / 2) :
    ‖f (w : ℂ) - f (z : ℂ) - fderiv ℝ f (z : ℂ) ((w : ℂ) - z)‖ ≤
      4 * C * (‖(w : ℂ) - z‖ / z.im) ^ 2 := by
  let r := ‖(w : ℂ) - z‖
  let S := closedBall (z : ℂ) r
  have hz := z.im_pos
  have hS : Convex ℝ S := convex_closedBall _ _
  have hsz : (z : ℂ) ∈ S := mem_closedBall_self (norm_nonneg _)
  have hsw : (w : ℂ) ∈ S := by simp [S, r, mem_closedBall, dist_eq_norm]
  have hbound (u : ℂ) (hu : u ∈ S) : z.im / 2 ≤ u.im := by
    have hd : ‖u - (z : ℂ)‖ ≤ r := by simpa only [S, mem_closedBall, dist_eq_norm] using hu
    have him := neg_le_abs ((u - (z : ℂ)).im)
    have hh := Complex.abs_im_le_norm (u - (z : ℂ))
    rw [Complex.sub_im] at him hh
    rw [show (z : ℂ).im = z.im from rfl] at him hh
    change r ≤ z.im / 2 at hw
    linarith
  have hpos (u : ℂ) (hu : u ∈ S) : 0 < u.im := (half_pos hz).trans_le (hbound u hu)
  have hff (u : ℂ) (hu : u ∈ S) : ContDiffAt ℝ 2 f u := hf ⟨u, hpos u hu⟩
  have hfd (u : ℂ) (hu : u ∈ S) : DifferentiableAt ℝ (fderiv ℝ f) u :=
    ((hff u hu).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd2 (u : ℂ) (hu : u ∈ S) : ‖fderiv ℝ (fderiv ℝ f) u‖ ≤ 4 * C / z.im ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h3 : (z.im / 2) ^ 2 * ‖fderiv ℝ (fderiv ℝ f) u‖ ≤ C :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos hz).le (hbound u hu) 2)
        (norm_nonneg _)).trans (h2 ⟨u, hpos u hu⟩)
    linarith
  have hd1 (u : ℂ) (hu : u ∈ S) :
      ‖fderiv ℝ f u - fderiv ℝ f (z : ℂ)‖ ≤ 4 * C / z.im ^ 2 * r :=
    (hS.norm_image_sub_le_of_norm_fderiv_le hfd hd2 hsz hu).trans
      (mul_le_mul_of_nonneg_left
        (by simpa only [S, mem_closedBall, dist_eq_norm] using hu) (by positivity))
  have hfd' (u : ℂ) (hu : u ∈ S) := (hff u hu).differentiableAt (by norm_num)
  apply (hS.norm_image_sub_le_of_norm_fderiv_le' hfd' hd1 hsz hsw).trans_eq
  unfold r
  ring

end BrownianEstimates

/-- Uniform Taylor control for arbitrary displacements. The large-distance
case uses boundedness of the test and the scaled linear term only. -/
theorem brownian_uniform_taylor (Γ : Subgroup SL(2, ℝ)) (v : OrbitSurface Γ → ℝ)
    (hv : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ v) (z : ℂ))
    (hs : HasCompactSupport v) :
    ∃ C : ℝ, 0 < C ∧ (∀ z : ℍ, z.im * ‖fderiv ℝ (realComplexLift Γ v) (z : ℂ)‖ ≤ C) ∧
      ∀ z w : ℍ, ‖v (OrbitSurface.projection Γ w) - v (OrbitSurface.projection Γ z) -
        fderiv ℝ (realComplexLift Γ v) (z : ℂ) ((w : ℂ) - z)‖ ≤
          C * (‖(w : ℂ) - z‖ / z.im) ^ 2 := by
  let f := realComplexLift Γ v
  have hc : Continuous v := by
    apply (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.continuous_iff.mpr
    have he : v ∘ OrbitSurface.projection Γ = f ∘ UpperHalfPlane.coe := by
      funext w
      exact (realComplexLift_projection Γ v w).symm
    rw [he]
    exact continuous_iff_continuousAt.mpr fun w =>
      (hv w).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hc
  obtain ⟨C, hC, hr⟩ := BrownianEstimates.uniform_derivatives Γ v hv hs
  have hB' : 0 ≤ B := (norm_nonneg _).trans (hB (OrbitSurface.projection Γ UpperHalfPlane.I))
  refine ⟨8 * B + 4 * C, by positivity, fun z => (hr z).1.trans (by linarith), ?_⟩
  intro z w
  by_cases hw : ‖(w : ℂ) - z‖ ≤ z.im / 2
  · rw [← realComplexLift_projection Γ v w, ← realComplexLift_projection Γ v z]
    exact (BrownianEstimates.local_remainder hv hC (fun u => (hr u).2) z w hw).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  let r := ‖(w : ℂ) - z‖ / z.im
  have hz := z.im_pos
  have hhalf : 1 / 2 ≤ r := (le_div_iff₀ hz).mpr (by linarith)
  have hr0 : 0 ≤ r := by linarith
  have hl : ‖fderiv ℝ f (z : ℂ) ((w : ℂ) - z)‖ ≤ C * r := by
    refine ((fderiv ℝ f (z : ℂ)).le_opNorm _).trans ?_
    calc
      _ = z.im * ‖fderiv ℝ f (z : ℂ)‖ * r := by unfold r; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hr z).1 hr0
  have hq : ‖v (OrbitSurface.projection Γ w) - v (OrbitSurface.projection Γ z)‖ ≤ B + B :=
    (norm_sub_le _ _).trans (add_le_add (hB _) (hB _))
  refine (norm_sub_le _ _).trans ((add_le_add hq hl).trans ?_)
  have hr1 : 1 / 4 ≤ r ^ 2 := by nlinarith
  have hr2 : r ≤ 4 * r ^ 2 := by nlinarith
  change B + B + C * r ≤ (8 * B + 4 * C) * r ^ 2
  linear_combination 8 * mul_le_mul_of_nonneg_left hr1 hB' + mul_le_mul_of_nonneg_left hr2 hC.le

end WP.V5.Local.ConformalWitness.AnchoredHull
