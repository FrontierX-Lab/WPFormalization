import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingPhysicalKernel
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.RectangularRowsOperatorContinuity
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalKernelHolomorphicMatrix

/-! The true separated periodized model row gives one operator across
the entire spectral domain and the entire physical waist window. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory InnerProductSpace
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

private abbrev Point := ℝ × ℝ
private abbrev Domain := {z : ℂ | 1/2 < z.re}

set_option maxHeartbeats 1900000 in
-- The same operator is identified on overlapping measured physical windows.
/-- The exact physical kernels have jointly continuous Hilbert rows and
are holomorphic as actual bounded operators at each waist. -/
theorem exists_actual_pinching_physical_operator_family {T I : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] [Countable I]
    (ell : T → ℝ) (he : Continuous ell) (he₀ : ∀ p, 0 ≤ ell p)
    (A A₁ B : ℝ) (hA : 0 < A) (hAA : A ≤ A₁) (hBA : B < A)
    (hOpen : ∀ p, ell p = 0 → B ≤ A/2 ∧ B < 1)
    (J κ₁ κ₂ : ℝ → ℝ) (hJ : Measurable J) (hκ₁ : Measurable κ₁) (hκ₂ : Measurable κ₂)
    (C : ℝ) (hC : 0 ≤ C)
    (hCutoff : ∀ (p : T) (a b : ℝ), a ∈ Icc A A₁ → b ≤ B →
      ‖J b‖*(‖2*a*κ₁ a+((ell p)^2+a^2)*κ₂ a‖ + 2*‖((ell p)^2+a^2)*κ₁ a‖) ≤ C)
    (hLocal : ∀ z₀ ∈ {z : ℂ | 1/2 < z.re}, ∃ V : Set ℂ, IsOpen V ∧ z₀ ∈ V ∧
      V ⊆ {z : ℂ | 1/2 < z.re} ∧ ∃ W : ℝ → ℝ, MemLp W 2 volume ∧
      ∀ (p : T) (z : ℂ), z ∈ V → ∀ a b t v : ℝ, a ∈ Icc A A₁ → b ≤ B →
        ‖pinchingSeparatedGreenRow z (ell p) a b (t-v)‖ +
          ‖pinchingSeparatedNormalRow z (ell p) a b (t-v)‖ ≤ ‖W b‖)
    (e : HilbertBasis I ℂ (Lp ℂ 2 (literalPinchingBandArea A A₁))) :
    let μ := literalPinchingFullArea
    let ν := literalPinchingBandArea A A₁
    let K (t : T) (z : ℂ) := literalPinchingCutoffKernel z (ell t) A A₁ B J κ₁ κ₂
    ∃ L : T → ℂ → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ,
      (∀ t z, 1/2 < z.re → ∀ f : Lp ℂ 2 ν,
        L t z f =ᵐ[μ] fun x => ∫ y, K t z (x,y)*f y ∂ν) ∧
      (∀ t, AnalyticOnNhd ℂ (L t) {z : ℂ | 1/2 < z.re}) ∧
      Continuous (fun p : T × Domain => L p.1 p.2.val) ∧
      ∃ U : T × Domain → lp (fun _ : I => Lp ℂ 2 μ) 2, Continuous U ∧
        ∀ p i, U p i = L p.1 p.2.val (e i) := by
  classical
  dsimp only
  let μ := literalPinchingFullArea
  let ν := literalPinchingBandArea A A₁
  let H := Lp ℂ 2 μ
  let X := Lp ℂ 2 ν
  let K (t : T) (z : ℂ) := literalPinchingCutoffKernel z (ell t) A A₁ B J κ₁ κ₂
  let D := {z : ℂ | 1/2 < z.re}
  let : SigmaFinite μ := by unfold μ literalPinchingFullArea; infer_instance
  let : IsFiniteMeasure ν := by unfold ν literalPinchingBandArea; infer_instance
  let Valid (t : T) (z : ℂ) (L : X →L[ℂ] H) := ∀ f : X,
    L f =ᵐ[μ] fun x => ∫ y, K t z (x,y)*f y ∂ν
  have hUnique (t : T) (z : ℂ) (L M : X →L[ℂ] H) (hL : Valid t z L) (hM : Valid t z M) :
      L = M := by
    apply ContinuousLinearMap.ext
    intro f
    exact Lp.ext ((hL f).trans (hM f).symm)
  have hWindow (V : Set ℂ) (hV : V ⊆ D) (W : ℝ → ℝ) (hW : MemLp W 2 volume)
      (hB : ∀ (p : T) (z : ℂ), z ∈ V → ∀ a b t v : ℝ, a ∈ Icc A A₁ → b ≤ B →
        ‖pinchingSeparatedGreenRow z (ell p) a b (t-v)‖ +
          ‖pinchingSeparatedNormalRow z (ell p) a b (t-v)‖ ≤ ‖W b‖) :
      ∃ M : T × V → X →L[ℂ] H, (∀ p, Valid p.1 p.2.val (M p)) ∧
        ∃ U : T × V → lp (fun _ : I => H) 2, Continuous U ∧ ∀ p i, U p i = M p (e i) := by
    exact exists_literal_pinching_cutoff_hilbert_rows
      (fun p : T × V => p.2.val) (fun p : T × V => ell p.1)
      (continuous_subtype_val.comp continuous_snd) (he.comp continuous_fst)
      (fun p => hV p.2.property) (fun p => he₀ p.1)
      A A₁ B hA hAA hBA (fun p => hOpen p.1) J κ₁ κ₂ hJ hκ₁ hκ₂ C hC
      (fun p => hCutoff p.1) W hW (fun p => hB p.1 p.2.val p.2.property) e
  have hExists (t : T) (z : Domain) : ∃ L : X →L[ℂ] H, Valid t z.val L ∧
      ∃ U : lp (fun _ : I => H) 2, ∀ i, U i = L (e i) := by
    obtain ⟨V,hO,hz,hV,W,hW,hB⟩ := hLocal z.val z.property
    obtain ⟨M,hM,U,_,hU⟩ := hWindow V hV W hW hB
    let p : T × V := (t,⟨z.val,hz⟩)
    exact ⟨M p,hM p,U p,hU p⟩
  choose M hM U hU using hExists
  let L (t : T) (z : ℂ) : X →L[ℂ] H := if hz : z ∈ D then M t ⟨z,hz⟩ else 0
  have hL (t : T) (z : ℂ) (hz : z ∈ D) : Valid t z (L t z) := by
    change Valid t z (if h : z ∈ D then M t ⟨z,h⟩ else 0)
    rw [dite_eq_left hz]
    exact hM t ⟨z,hz⟩
  let VRows (p : T × Domain) := U p.1 p.2
  have hRows (p : T × Domain) (i : I) : VRows p i = L p.1 p.2.val (e i) := by
    change U p.1 p.2 i = (if h : p.2.val ∈ D then M p.1 ⟨p.2.val,h⟩ else 0) (e i)
    rw [dite_eq_left p.2.property]
    exact hU p.1 p.2 i
  have hVRows : Continuous VRows := by
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨V,hO,hz,hV,W,hW,hB⟩ := hLocal p.2.val p.2.property
    obtain ⟨M',hM',U',hU'C,hU'⟩ := hWindow V hV W hW hB
    let N : Set (T × Domain) := {q | q.2.val ∈ V}
    have hN : IsOpen N := hO.preimage (continuous_subtype_val.comp continuous_snd)
    let f (q : N) : T × V := (q.val.1,⟨q.val.2.val,q.property⟩)
    have hf : Continuous f := (continuous_fst.comp continuous_subtype_val).prodMk
      (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) _)
    have hEq (q : N) : VRows q.val = U' (f q) := by
      have hOp := hUnique q.val.1 q.val.2.val (L q.val.1 q.val.2.val) (M' (f q))
        (hL q.val.1 q.val.2.val q.val.2.property) (hM' (f q))
      apply Subtype.ext
      funext i
      exact (hRows q.val i).trans ((congrArg (fun Q : X →L[ℂ] H => Q (e i)) hOp).trans (hU' (f q) i).symm)
    have hCont : Continuous (N.domRestrict VRows) := (hU'C.comp hf).congr (fun q => (hEq q).symm)
    exact (continuousOn_iff_continuous_domRestrict.mpr hCont).continuousAt (hN.mem_nhds hz)
  have hLC : Continuous (fun p : T × Domain => L p.1 p.2.val) :=
    continuous_operator_of_rectangular_rows e _ VRows hVRows hRows
  have hLA (t : T) : AnalyticOnNhd ℂ (L t) D := by
    intro z hz
    obtain ⟨V,hO,hzV,hV,W,hW,hB⟩ := hLocal z hz
    let B₀ (x : Point) := C*W x.1
    have hB₀ : MemLp B₀ 2 μ := by
      change MemLp (C • fun x : Point => W x.1) 2 μ
      exact (hW.comp_fst ((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1))).const_smul C
    have hOne : MemLp (fun _ : Point => (1 : ℝ)) 2 ν := memLp_const _
    have hK (a : ℂ) (ha : a ∈ V) := literal_pinching_cutoff_kernel_measurable_and_bound
      a (ell t) A A₁ B (hV ha) (he₀ t) hA hAA hBA J κ₁ κ₂ hJ hκ₁ hκ₂ C hC
      (hCutoff t) W (hB t a ha)
    have hDom (a : ℂ) (ha : a ∈ V) (x y : Point) : ‖K t a (x,y)‖ ≤ ‖B₀ x‖ :=
      (hK a ha).2 x y
    have hMem (a : ℂ) (ha : a ∈ V) : MemLp (K t a) 2 (μ.prod ν) :=
      (exists_physical_product_kernel_operator μ ν (K t a) (hK a ha).1 B₀
        (fun _ => 1) hB₀ hOne (fun x y => by simpa only [norm_one,mul_one] using hDom a ha x y)).1
    have hBP : MemLp (fun x : Point × Point => B₀ x.1) 2 (μ.prod ν) := hB₀.comp_fst ν
    have hPt : ∀ᵐ x ∂μ.prod ν, DifferentiableOn ℂ (fun a => K t a x) V :=
      Eventually.of_forall fun x => ((analyticOnNhd_literal_pinching_cutoff_kernel_point
        (ell t) A A₁ B (he₀ t) hA hBA J κ₁ κ₂ x).mono hV).differentiableOn
    have hCont : ContinuousOn (L t) V := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      let f (a : V) : T × Domain := (t,⟨a.val,hV a.property⟩)
      have hf : Continuous f := continuous_const.prodMk
        (Continuous.subtype_mk continuous_subtype_val (fun x : V => hV x.property))
      exact hLC.comp hf
    exact physical_kernel_operator_analyticOnNhd μ ν V hO (K t) hMem (fun x => B₀ x.1) hBP
      (Eventually.of_forall fun x a ha => hDom a ha x.1 x.2) hPt (L t) hCont
      (fun a ha => hL t a (hV ha)) z hzV
  exact ⟨L,hL,hLA,hLC,VRows,hVRows,hRows⟩

end WP.V5.Spectral.SchulzeExact
