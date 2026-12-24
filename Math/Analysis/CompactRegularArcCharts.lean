import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Normal coordinates on a compact regular arc and quantitative control of smooth chart changes. -/

section

/-! An embedding on a compact subset extends injectively to a neighborhood
when there is a genuine local inverse at every point of the subset. -/

open Metric Set Topology

namespace WP.Spectral.RelativeGeodesic

/-- The original compact set has an open injective neighborhood. For
each pair of compact points, local injectivity handles the diagonal and
continuity into a Hausdorff space separates distinct points. -/
theorem exists_open_injective_neighborhood_of_compact_local_injOn
    {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsCompact K) (F : X → Y) (hF : Continuous F) (hKInj : InjOn F K)
    (hLocal : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn F U) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ InjOn F U := by
  let bad := {p : X × X | p.1 ≠ p.2 ∧ F p.1 = F p.2}
  have hGood : K ×ˢ K ⊆ (closure bad)ᶜ := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ hBad
    by_cases he : x = y
    · subst y
      obtain ⟨V, hV, hxV, hVInj⟩ := hLocal x hx
      have hVV : V ×ˢ V ∈ 𝓝 (x, x) := (hV.prod hV).mem_nhds ⟨hxV, hxV⟩
      obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, ⟨hne, hSame⟩⟩ := mem_closure_iff_nhds.mp hBad _ hVV
      exact hne (hVInj ha hb hSame)
    · have hDifferent : IsOpen {p : X × X | F p.1 ≠ F p.2} :=
        (isClosed_eq (hF.comp continuous_fst) (hF.comp continuous_snd)).isOpen_compl
      have hD : {p : X × X | F p.1 ≠ F p.2} ∈ 𝓝 (x, y) :=
        hDifferent.mem_nhds (fun h => he (hKInj hx hy h))
      obtain ⟨⟨a, b⟩, hneq, ⟨_, hSame⟩⟩ := mem_closure_iff_nhds.mp hBad _ hD
      exact hneq hSame
  obtain ⟨ε, hε, hSub⟩ := (hK.prod hK).exists_thickening_subset_open
    isClosed_closure.isOpen_compl hGood
  refine ⟨thickening ε K, isOpen_thickening, self_subset_thickening hε K, ?_⟩
  intro x hx y hy hSame
  by_contra hne
  obtain ⟨a, ha, hxa⟩ := mem_thickening_iff.mp hx
  obtain ⟨b, hb, hyb⟩ := mem_thickening_iff.mp hy
  have hNear : (x, y) ∈ thickening ε (K ×ˢ K) := mem_thickening_iff.mpr
    ⟨(a, b), ⟨ha, hb⟩, by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hxa, hyb⟩⟩
  exact hSub hNear (subset_closure ⟨hne, hSame⟩)

end WP.Spectral.RelativeGeodesic

end

/-! One smooth open chart from genuine local inverses along a compact
injective subset. -/

noncomputable section
set_option autoImplicit false

open Filter Function Set Topology
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- A smooth map which is injective on a compact subset and has
invertible derivatives there defines one smooth open partial
homeomorphism on a neighborhood of that same subset. -/
theorem exists_smooth_openPartialHomeomorph_of_compact_embedding
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set X} (hK : IsCompact K) (F : X → Y) (hF : ContDiff ℝ ∞ F)
    (hKInj : InjOn F K)
    (hD : ∀ x ∈ K, ∃ D : X ≃L[ℝ] Y, HasFDerivAt F (D : X →L[ℝ] Y) x)
    (V : Set Y) (hV : IsOpen V) (hKV : F '' K ⊆ V) :
    ∃ e : OpenPartialHomeomorph X Y,
      (e : X → Y) = F ∧ K ⊆ e.source ∧ e.target ⊆ V ∧
      ∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y := by
  classical
  let good := (fderiv ℝ F) ⁻¹' range ((↑) : (X ≃L[ℝ] Y) → X →L[ℝ] Y)
  have hGood : IsOpen good := ContinuousLinearEquiv.isOpen.preimage (hF.continuous_fderiv (by simp))
  have hKGood : K ⊆ good := by
    intro x hx
    obtain ⟨D, hD⟩ := hD x hx
    exact ⟨D, hD.fderiv.symm⟩
  have hLocal (x : X) (hx : x ∈ good) :
      ∃ e : OpenPartialHomeomorph X Y, (e : X → Y) = F ∧ x ∈ e.source ∧
        ContDiffAt ℝ ∞ e.symm (F x) := by
    obtain ⟨D, hD⟩ := hx
    have hFD : HasFDerivAt F (D : X →L[ℝ] Y) x := by
      rw [hD]
      exact (hF.differentiable (by simp) x).hasFDerivAt
    have hSmooth : ContDiffAt ℝ ∞ F x := hF.contDiffAt
    let e := hSmooth.toOpenPartialHomeomorph F hFD (by simp)
    have heX : x ∈ e.source := hSmooth.mem_toOpenPartialHomeomorph_source hFD (by simp)
    have heY : F x ∈ e.target := e.map_source heX
    have heInv : e.symm (F x) = x := e.left_inv heX
    refine ⟨e, rfl, heX, e.contDiffAt_symm (f₀' := D) heY ?_ ?_⟩
    · rwa [heInv]
    · rwa [heInv]
  obtain ⟨W, hW, hKW, hWInj⟩ := exists_open_injective_neighborhood_of_compact_local_injOn
    hK F hF.continuous hKInj (fun x hx => by
      obtain ⟨e, he, hxe, _⟩ := hLocal x (hKGood hx)
      exact ⟨e.source, e.open_source, hxe, he ▸ e.injOn⟩)
  let U := (W ∩ good) ∩ F ⁻¹' V
  have hU : IsOpen U := (hW.inter hGood).inter (hV.preimage hF.continuous)
  have hKU : K ⊆ U := fun x hx =>
    ⟨⟨hKW hx, hKGood hx⟩, hKV (mem_image_of_mem F hx)⟩
  have hUInj : InjOn F U := hWInj.mono (fun _ hx => hx.1.1)
  have hOpen : IsOpenMap (fun x : U => F x.val) := by
    intro S hS
    let A := ((↑) : U → X) '' S
    have hA : IsOpen A := hU.isOpenMap_subtype_val S hS
    rw [show (fun x : U => F x.val) '' S = F '' A from (image_image _ _ _).symm]
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    have hxU : x ∈ U := by
      obtain ⟨z, _, rfl⟩ := hx
      exact z.property
    obtain ⟨j, hj, hxJ, _⟩ := hLocal x hxU.1.2
    have hJOpen : IsOpen (j '' (A ∩ j.source)) :=
      j.isOpen_image_of_subset_source (hA.inter j.open_source) inter_subset_right
    have hJMap : F x ∈ j '' (A ∩ j.source) :=
      ⟨x, ⟨hx, hxJ⟩, congrFun hj x⟩
    apply mem_of_superset (hJOpen.mem_nhds hJMap)
    rw [hj]
    exact image_mono inter_subset_left
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hUInj.toPartialEquiv F U)
    hF.continuous.continuousOn hOpen hU
  have he : (e : X → Y) = F := rfl
  have heSource : e.source = U := rfl
  have heTarget : e.target = F '' U := rfl
  refine ⟨e, he, heSource.symm ▸ hKU, ?_, ?_⟩
  · rw [heTarget]
    exact image_subset_iff.mpr inter_subset_right
  · intro y hy
    let x := e.symm y
    have hx : x ∈ U := e.map_target hy
    have hxy : F x = y := by rw [← he]; exact e.right_inv hy
    obtain ⟨j, hj, hxJ, hJSmooth⟩ := hLocal x hx.1.2
    have hxJ' : j x = y := (congrFun hj x).trans hxy
    have hyJ : y ∈ j.target := hxJ' ▸ j.map_source hxJ
    have hjx : j.symm y = x := by rw [← hxJ', j.left_inv hxJ]
    have hSmooth : ContDiffAt ℝ ∞ j.symm y := hxy ▸ hJSmooth
    apply hSmooth.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hy, j.open_target.mem_nhds hyJ,
      (j.symm.continuousAt hyJ) (hU.mem_nhds (hjx.symm ▸ hx))] with z hz hzJ hzU
    apply hUInj (e.map_target hz) hzU
    rw [← congrFun hj (j.symm z), j.right_inv hzJ, ← congrFun he (e.symm z), e.right_inv hz]

end WP.Spectral.RelativeGeodesic

end

/-! A smooth normal-coordinate neighborhood of an arbitrary original
regular embedded arc, retaining its literal real parameter. -/

noncomputable section
set_option autoImplicit false

open Metric Set Topology
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- Read the normal coordinate of a smooth complex plane arc without
changing its written real parameter. -/
def originalArcNormalMap (q : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  q p.1 + p.2 • (Complex.I * deriv q p.1)

theorem originalArcNormalMap_contDiff (q : ℝ → ℂ) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (originalArcNormalMap q) := by
  have hq' := (contDiff_infty_iff_deriv.mp hq).2
  exact (hq.comp contDiff_fst).add
    (contDiff_snd.smul (contDiff_const.mul (hq'.comp contDiff_fst)))

/-- At the zero section the two derivative vectors are precisely the
original tangent and its rotation by a right angle. -/
theorem originalArcNormalMap_has_invertible_fderiv_at_zero
    (q : ℝ → ℂ) (hq : ContDiff ℝ ∞ q) (t : ℝ) (hReg : deriv q t ≠ 0) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] ℂ,
      HasFDerivAt (originalArcNormalMap q) (L : (ℝ × ℝ) →L[ℝ] ℂ) (t, 0) := by
  let d := deriv q t
  let mulD : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 d hReg)
  let L := Complex.equivRealProdCLM.symm.trans mulD
  have hL (v : ℝ × ℝ) : L v = d * ((v.1 : ℂ) + v.2 * Complex.I) := by
    change d * Complex.equivRealProdCLM.symm v = _
    rw [Complex.equivRealProdCLM_symm_apply]
  have hq' := (contDiff_infty_iff_deriv.mp hq).2
  have hD : DifferentiableAt ℝ (fun p : ℝ × ℝ => Complex.I * deriv q p.1) (t, 0) :=
    ((contDiff_const.mul (hq'.comp contDiff_fst)).differentiable (by simp)).differentiableAt
  have hqD : HasDerivAt q d t := (hq.differentiable (by simp) t).hasDerivAt
  have hFst : HasFDerivAt (fun p : ℝ × ℝ => p.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (t, 0) := hasFDerivAt_fst
  have hQ := hqD.hasFDerivAt.comp (t, (0 : ℝ)) hFst
  have hN := hasFDerivAt_snd.smul hD.hasFDerivAt
  let A := (ContinuousLinearMap.toSpanSingleton ℝ d).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let B := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Complex.I * d)
  have hDerivative : HasFDerivAt (originalArcNormalMap q) (A + B) (t, 0) := by
    have hn : HasFDerivAt (fun p : ℝ × ℝ => p.2 • (Complex.I * deriv q p.1)) B (t, 0) := by
      change HasFDerivAt (fun p : ℝ × ℝ => p.2 • (Complex.I * deriv q p.1))
        ((0 : ℝ) • fderiv ℝ (fun p : ℝ × ℝ => Complex.I * deriv q p.1) (t, 0) + B) (t, 0) at hN
      simpa only [zero_smul, zero_add] using hN
    exact hQ.add hn
  have hEq : (L : (ℝ × ℝ) →L[ℝ] ℂ) = A + B := by
    apply ContinuousLinearMap.ext
    intro v
    change L v = A v + B v
    rw [hL]
    simp only [A, B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul]
    rw [show (ContinuousLinearMap.fst ℝ ℝ ℝ) v = v.1 from rfl,
      show (ContinuousLinearMap.snd ℝ ℝ ℝ) v = v.2 from rfl]
    ring
  exact ⟨L, hEq.symm ▸ hDerivative⟩

/-- Choose one injective normal neighborhood over the entire compact
original arc, inside any prescribed ambient open sheet. -/
theorem exists_original_arc_injective_normal_neighborhood
    (q : ℝ → ℂ) (hq : ContDiff ℝ ∞ q) {a b : ℝ}
    (hSimple : InjOn q (Icc a b))
    (hReg : ∀ t ∈ Icc a b, deriv q t ≠ 0)
    (V : Set ℂ) (hV : IsOpen V) (hInside : q '' Icc a b ⊆ V) :
    ∃ U : Set (ℝ × ℝ),
      IsOpen U ∧ (Icc a b ×ˢ ({0} : Set ℝ)) ⊆ U ∧
      InjOn (originalArcNormalMap q) U ∧ originalArcNormalMap q '' U ⊆ V := by
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ ({0} : Set ℝ)
  let N := originalArcNormalMap q
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hN : ContDiff ℝ ∞ N := originalArcNormalMap_contDiff q hq
  have hZero (s : ℝ) : N (s, 0) = q s := by simp [N, originalArcNormalMap]
  have hInj : InjOn N K := by
    rintro ⟨s, r₁⟩ ⟨hs, hs0⟩ ⟨t, r₂⟩ ⟨ht, ht0⟩ he
    have h₁ : r₁ = 0 := hs0
    have h₂ : r₂ = 0 := ht0
    subst r₁
    subst r₂
    rw [hZero, hZero] at he
    exact Prod.ext (hSimple hs ht he) rfl
  have hLocal (x : ℝ × ℝ) (hx : x ∈ K) :
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ x ∈ U ∧ InjOn N U := by
    obtain ⟨t, r⟩ := x
    have hr : r = 0 := hx.2
    subst r
    obtain ⟨L, hL⟩ := originalArcNormalMap_has_invertible_fderiv_at_zero q hq t (hReg t hx.1)
    have hSmooth : ContDiffAt ℝ ∞ N (t, 0) := hN.contDiffAt
    let e := hSmooth.toOpenPartialHomeomorph N hL (by simp)
    exact ⟨e.source, e.open_source, hSmooth.mem_toOpenPartialHomeomorph_source hL (by simp), e.injOn⟩
  obtain ⟨U, hU, hKU, hIn⟩ := exists_open_injective_neighborhood_of_compact_local_injOn
    hK N hN.continuous hInj hLocal
  refine ⟨U ∩ N ⁻¹' V, hU.inter (hV.preimage hN.continuous), ?_,
    hIn.mono inter_subset_left, image_subset_iff.mpr inter_subset_right⟩
  rintro ⟨t, r⟩ hx
  refine ⟨hKU hx, ?_⟩
  have hr : r = 0 := hx.2
  subst r
  change N (t, 0) ∈ V
  rw [hZero]
  exact hInside (mem_image_of_mem q hx.1)

end WP.Spectral.RelativeGeodesic

end

/-! A sufficiently small change of an original arc in ambient C1
coordinates is also sufficiently small in its own smooth chart. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter Metric Set
open scoped ContDiff Topology

namespace WP.Spectral.RelativeGeodesic

/-- Uniform continuity of a chart and its derivative on one compact
neighborhood gives the quantitative input for actual supported motion. -/
theorem exists_small_chart_error_of_C1_close
    (χ : ℂ → ℂ) (q : ℝ → ℂ) (hq : ContDiff ℝ ∞ q)
    (U : Set ℂ) (hU : IsOpen U) (hχ : ∀ z ∈ U, ContDiffAt ℝ ∞ χ z)
    {a b η : ℝ} (hQ : q '' Icc a b ⊆ U) (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∀ (r : ℝ → ℂ), ContDiff ℝ ∞ r →
      EqOn r q (Icc a b)ᶜ →
      (∀ x ∈ Icc a b, ‖r x - q x‖ ≤ ε ∧ ‖deriv r x - deriv q x‖ ≤ ε) →
      r '' Icc a b ⊆ U ∧
      let g (x : ℝ) := χ (r x) - χ (q x)
      ContDiff ℝ ∞ g ∧ ∀ x : ℝ, ‖g x‖ ≤ η ∧ ‖deriv g x‖ ≤ η := by
  let K := q '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image hq.continuous
  obtain ⟨d₁, hd₁, hK₁⟩ := hK.exists_cthickening_subset_open hU hQ
  obtain ⟨d₂, hd₂, hK₂⟩ := hK.exists_isCompact_cthickening
  let d := min d₁ d₂
  let W := cthickening d K
  have hW : IsCompact W := hK₂.of_isClosed_subset isClosed_cthickening
    (cthickening_mono (min_le_right _ _) _)
  have hWU : W ⊆ U := (cthickening_mono (min_le_left _ _) _).trans hK₁
  have hDiff : ContDiffOn ℝ ∞ χ U := fun z hz => (hχ z hz).contDiffWithinAt
  have hOrd := hDiff.continuousOn.mono hWU
  have hF := (hDiff.continuousOn_fderiv_of_isOpen hU (by simp)).mono hWU
  obtain ⟨B₁, hB₁⟩ := hW.exists_bound_of_continuousOn hF
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hq.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).continuous_deriv_one.continuousOn
  let B := max 1 (max B₁ B₂)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hB₁' : B₁ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB₂' : B₂ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  let k := η / (2 * B)
  have hKpos : 0 < k := div_pos hη (by positivity)
  obtain ⟨u, hu, hUχ⟩ := Metric.uniformContinuousOn_iff.mp
    (hW.uniformContinuousOn_of_continuous hOrd) η hη
  obtain ⟨v, hv, hUχ'⟩ := Metric.uniformContinuousOn_iff.mp
    (hW.uniformContinuousOn_of_continuous hF) k hKpos
  let ε := min (min d (u / 2)) (min (v / 2) k)
  have hε : 0 < ε := by
    exact lt_min (lt_min (lt_min hd₁ hd₂) (half_pos hu))
      (lt_min (half_pos hv) hKpos)
  have hεd : ε ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  have hεu : ε < u := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hu)
  have hεv : ε < v := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hv)
  have hεk : ε ≤ k := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, fun r hr hEq hNear => ?_⟩
  have hPoints (x : ℝ) (hx : x ∈ Icc a b) : r x ∈ W ∧ q x ∈ W := by
    have hxK : q x ∈ K := mem_image_of_mem q hx
    refine ⟨closedBall_subset_cthickening hxK d ?_, self_subset_cthickening _ hxK⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (hNear x hx).1.trans hεd
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hWU (hPoints x hx).1
  let g (x : ℝ) := χ (r x) - χ (q x)
  have hGerm (x : ℝ) (hx : x ∉ Icc a b) : g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    exact sub_eq_zero.mpr (congrArg χ (hEq hy))
  have hInAt (x : ℝ) (hx : x ∈ Icc a b) : ContDiffAt ℝ ∞ g x :=
    ((hχ _ (hWU (hPoints x hx).1)).comp x hr.contDiffAt).sub
      ((hχ _ (hWU (hPoints x hx).2)).comp x hq.contDiffAt)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, fun x => ?_⟩
  · intro x
    by_cases hx : x ∈ Icc a b
    · exact hInAt x hx
    exact contDiffAt_const.congr_of_eventuallyEq (hGerm x hx)
  by_cases hx : x ∈ Icc a b
  · obtain ⟨hrw, hqw⟩ := hPoints x hx
    have hD : dist (r x) (q x) ≤ ε := by simpa only [dist_eq_norm] using (hNear x hx).1
    have hVal : ‖g x‖ ≤ η := by
      apply le_of_lt
      simpa only [g, dist_eq_norm] using (hUχ _ hrw _ hqw (hD.trans_lt hεu))
    let A := fderiv ℝ χ (r x)
    let D := fderiv ℝ χ (q x)
    have hAD : ‖A - D‖ ≤ k := by
      apply le_of_lt
      simpa only [A, D, dist_eq_norm] using (hUχ' _ hrw _ hqw (hD.trans_lt hεv))
    have hDerivR : HasDerivAt (χ ∘ r) (A (deriv r x)) x :=
      ((hχ _ (hWU hrw)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
        (hr.differentiable (by simp) x).hasDerivAt
    have hDerivQ : HasDerivAt (χ ∘ q) (D (deriv q x)) x :=
      ((hχ _ (hWU hqw)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
        (hq.differentiable (by simp) x).hasDerivAt
    have hDeriv : deriv g x = A (deriv r x) - D (deriv q x) :=
      (HasDerivAt.sub hDerivR hDerivQ).deriv
    have hForm : A (deriv r x) - D (deriv q x) =
        A (deriv r x - deriv q x) + (A - D) (deriv q x) := by
      simp only [map_sub, sub_apply]
      abel
    refine ⟨hVal, ?_⟩
    change ‖deriv g x‖ ≤ η
    rw [hDeriv, hForm]
    have hD₁ : ‖A (deriv r x - deriv q x)‖ ≤ B * k := by
      exact (A.le_opNorm _).trans
        (mul_le_mul ((hB₁ _ hrw).trans hB₁') ((hNear x hx).2.trans hεk) (norm_nonneg _) hB.le)
    have hD₂ : ‖(A - D) (deriv q x)‖ ≤ k * B := by
      exact ((A - D).le_opNorm _).trans
        (mul_le_mul hAD ((hB₂ _ hx).trans hB₂') (norm_nonneg _) hKpos.le)
    calc
      _ ≤ ‖A (deriv r x - deriv q x)‖ + ‖(A - D) (deriv q x)‖ := norm_add_le _ _
      _ ≤ B * k + k * B := add_le_add hD₁ hD₂
      _ = η := by dsimp only [k]; field_simp; ring
  · have he := hGerm x hx
    change ‖g x‖ ≤ η ∧ ‖deriv g x‖ ≤ η
    rw [he.eq_of_nhds, he.deriv_eq, deriv_const, norm_zero]
    exact ⟨hη.le, hη.le⟩

end WP.Spectral.RelativeGeodesic

end

/-! A transverse cutoff with finite Lipschitz bound for the original
normal-section perturbation. -/

noncomputable section
set_option autoImplicit false

open Filter Metric Set
open scoped ContDiff NNReal Topology

namespace WP.Spectral.RelativeGeodesic

/-- Every positive transverse radius has a smooth, Lipschitz cutoff
equal to one on the original axis. -/
theorem exists_smooth_lipschitz_axis_cutoff {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (β : ℝ → ℝ) (B : ℝ≥0), ContDiff ℝ ∞ β ∧ LipschitzWith B β ∧
      (∀ s, |β s| ≤ 1) ∧ β 0 = 1 ∧ (∀ s ∉ Icc (-ρ) ρ, β s = 0) := by
  let b : ContDiffBump (0 : ℝ) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let β : ℝ → ℝ := b
  have hβ : ContDiff ℝ ∞ β := b.contDiff
  have hδ := (hβ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).continuous_deriv_one
  have hOut (t : ℝ) (ht : t ∉ Icc (-ρ) ρ) : β t = 0 := by
    apply b.zero_of_le_dist
    change ρ ≤ dist t 0
    rw [Real.dist_eq, sub_zero]
    exact le_of_lt (lt_of_not_ge (fun h => ht (abs_le.mp h)))
  have hK : IsCompact (Icc (-ρ - 1) (ρ + 1)) := isCompact_Icc
  obtain ⟨x, hx, hMax⟩ := hK.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith)) hδ.abs.continuousOn
  let B := ‖deriv β x‖₊
  have hBound (t : ℝ) : ‖deriv β t‖₊ ≤ B := by
    by_cases ht : t ∈ Icc (-ρ - 1) (ρ + 1)
    · apply NNReal.coe_le_coe.mp
      change ‖deriv β t‖ ≤ ‖deriv β x‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact hMax ht
    have ht' : t ∉ Icc (-ρ) ρ := fun hg => ht
      ⟨(show -ρ - 1 ≤ -ρ by linarith).trans hg.1, hg.2.trans (show ρ ≤ ρ + 1 by linarith)⟩
    have hN : ∀ᶠ y in 𝓝 t, y ∉ Icc (-ρ) ρ := isClosed_Icc.isOpen_compl.mem_nhds ht'
    have he : β =ᶠ[𝓝 t] fun _ => 0 := hN.mono fun y hy => hOut y hy
    rw [he.deriv_eq, deriv_const, nnnorm_zero]
    exact zero_le
  refine ⟨β, B, hβ, lipschitzWith_of_nnnorm_deriv_le (hβ.differentiable (by simp)) hBound,
    ?_, b.one_of_mem_closedBall (mem_closedBall_self (half_pos hρ).le), hOut⟩
  intro s
  rw [abs_of_nonneg (b.nonneg' s)]
  exact b.le_one

end WP.Spectral.RelativeGeodesic

end

/-! Extend a small displacement of the original zero-normal-coordinate
curve to a small supported smooth displacement of its chart. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped ContDiff NNReal

namespace WP.Spectral.RelativeGeodesic

/-- A tangential and normal error on the real axis extends to the
rectangle of its two supports. The Lipschitz bound is explicit. -/
theorem exists_supported_axis_coordinate_displacement
    (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (C : ℝ≥0) (hLipg : LipschitzWith C g)
    (η : ℝ≥0) (hBound : ∀ s : ℝ, ‖g s‖ ≤ η) {a b : ℝ}
    (hgOut : ∀ s ∉ Icc a b, g s = 0)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (B : ℝ≥0) (hLipβ : LipschitzWith B β)
    (hβBound : ∀ s : ℝ, |β s| ≤ 1) (hβZero : β 0 = 1) (ρ : ℝ)
    (hβOut : ∀ s ∉ Icc (-ρ) ρ, β s = 0) :
    ∃ (d : ℂ → ℂ) (S : Set ℂ),
      ContDiff ℝ ∞ d ∧ LipschitzWith (C + B * η) d ∧
      IsCompact S ∧ S = Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc (-ρ) ρ) ∧
      (∀ s : ℝ, d (s : ℂ) = g s) ∧ ∀ z ∉ S, d z = 0 := by
  let d (z : ℂ) := β z.im • g z.re
  let S := Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc (-ρ) ρ)
  have hSS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image
    Complex.equivRealProdCLM.symm.continuous
  have hd : ContDiff ℝ ∞ d :=
    (hβ.comp Complex.imCLM.contDiff).smul (hg.comp Complex.reCLM.contDiff)
  refine ⟨d, S, hd, ?_, hSS, rfl, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hRe : dist x.re y.re ≤ dist x y := by
      rw [Real.dist_eq, Complex.dist_eq, ← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have hIm : dist x.im y.im ≤ dist x y := by
      rw [Real.dist_eq, Complex.dist_eq, ← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    have hG : ‖g x.re - g y.re‖ ≤ C.val * dist x y := by
      rw [← dist_eq_norm]
      exact (hLipg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hRe C.coe_nonneg)
    have hBeta : |β x.im - β y.im| ≤ B.val * dist x y := by
      rw [← Real.dist_eq]
      exact (hLipβ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hIm B.coe_nonneg)
    have he : d x - d y =
        β x.im • (g x.re - g y.re) + (β x.im - β y.im) • g y.re := by
      dsimp only [d]
      module
    rw [dist_eq_norm, he]
    calc
      ‖β x.im • (g x.re - g y.re) + (β x.im - β y.im) • g y.re‖
          ≤ ‖β x.im • (g x.re - g y.re)‖ + ‖(β x.im - β y.im) • g y.re‖ := norm_add_le _ _
      _ ≤ C.val * dist x y + (B.val * dist x y) * η.val := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add
          ((mul_le_of_le_one_left (norm_nonneg _) (hβBound _)).trans hG)
          (mul_le_mul hBeta (hBound _) (norm_nonneg _) (mul_nonneg B.coe_nonneg dist_nonneg))
      _ = ((C + B * η : ℝ≥0) : ℝ) * dist x y := by
        rw [NNReal.coe_add, NNReal.coe_mul]
        change (C : ℝ) * dist x y + ((B : ℝ) * dist x y) * (η : ℝ) =
          ((C : ℝ) + (B : ℝ) * (η : ℝ)) * dist x y
        ring
  · intro s
    simp [d, hβZero]
  · intro z hz
    have hMem : ¬ (z.re ∈ Icc a b ∧ z.im ∈ Icc (-ρ) ρ) := by
      intro h
      exact hz ⟨(z.re, z.im), h, Complex.equivRealProdCLM.symm_apply_apply z⟩
    rcases not_and_or.mp hMem with hr | hi
    · rw [show d z = β z.im • g z.re from rfl, hgOut _ hr, smul_zero]
    · rw [show d z = β z.im • g z.re from rfl, hβOut _ hi, zero_smul]

end WP.Spectral.RelativeGeodesic

end
