import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CompactFourierKernelContinuity
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.AffineChartMeasure
import Mathlib.Topology.CompactOpen

/-! Moving physical multipliers on the original measured compact chart. -/

noncomputable section
set_option autoImplicit false

open Filter Function Set UnitAddTorus
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

/-- A fixed supported factor extends a physical profile across the
boundary of its open domain while retaining joint continuity. -/
theorem continuous_actual_supported_chart_weight
    {T : Type*} [TopologicalSpace T] (η : ℂ → ℂ) (hη : Continuous η)
    (V : Set ℂ) (hV : IsOpen V) (hηV : tsupport η ⊆ V)
    (f : T → ℂ → ℂ) (hf : ContinuousOn (uncurry f) (univ ×ˢ V)) :
    Continuous (fun p : T × ℂ => η p.2 ^ 2 * f p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p.2 ∈ V
  · have hOpen : IsOpen ((univ : Set T) ×ˢ V) := isOpen_univ.prod hV
    have hfAt := (hf p ⟨mem_univ _,hp⟩).continuousAt (hOpen.mem_nhds ⟨mem_univ _,hp⟩)
    exact ((hη.comp continuous_snd).pow 2).continuousAt.mul hfAt
  · have hComp : p.2 ∈ (tsupport η)ᶜ := fun h => hp (hηV h)
    have hNear : ∀ᶠ q in 𝓝 p, q.2 ∉ tsupport η :=
      continuous_snd.continuousAt.eventually ((isClosed_tsupport η).isOpen_compl.mem_nhds hComp)
    have hConst : ContinuousAt (fun _ : T × ℂ => (0 : ℂ)) p := continuousAt_const
    apply hConst.congr_of_eventuallyEq
    filter_upwards [hNear] with q hq
    simp [image_eq_zero_of_notMem_tsupport hq]

/-- The same physical profile provides a continuous weight in the
sup norm of the true Fourier torus and gives its literal measured readout. -/
theorem exists_actual_periodic_chart_weight
    {T : Type*} [TopologicalSpace T] (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (η : ℂ → ℂ) (hηc : HasCompactSupport η)
    (hηI : tsupport η ⊆ affinePhysicalSquare c δ '' (Ioo 0 1 ×ˢ Ioo 0 1))
    (ψ : T → ℂ → ℂ) (hψ : Continuous (uncurry ψ))
    (hZero : ∀ t z, z ∉ tsupport η → ψ t z = 0) :
    ∃ W : T → C(UnitAddTorus (Fin 2), ℂ), Continuous W ∧
      ∀ t v, W t v = ψ t (affinePhysicalSquare c δ (compactTorusSquareReadout v)) := by
  let a := affinePhysicalSquare c δ
  let b (z : ℂ) := ((z.re - c.re)/δ,(z.im - c.im)/δ)
  let A := a ⁻¹' tsupport η
  have hB : Continuous b := ((Complex.continuous_re.sub continuous_const).div_const _).prodMk
    ((Complex.continuous_im.sub continuous_const).div_const _)
  have hAffine : Continuous a := by
    unfold a affinePhysicalSquare
    fun_prop
  have hLeft (x : ℝ × ℝ) : b (a x) = x := by
    have hR : (a x).re = c.re + δ*x.1 := by simp [a,affinePhysicalSquare]
    have hI : (a x).im = c.im + δ*x.2 := by simp [a,affinePhysicalSquare]
    change (((a x).re-c.re)/δ,((a x).im-c.im)/δ) = _
    rw [hR,hI,add_sub_cancel_left,add_sub_cancel_left,
      mul_div_cancel_left₀ _ hδ.ne',mul_div_cancel_left₀ _ hδ.ne']
  have hAI : A ⊆ Ioo 0 1 ×ˢ Ioo 0 1 := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hηI hx
    exact (affinePhysicalSquare_injective c δ hδ he) ▸ hy
  have hA : IsCompact A := by
    have hEq : A = b '' tsupport η := by
      ext x
      constructor
      · intro hx
        exact ⟨a x,hx,hLeft x⟩
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨z,_,hz⟩ := hηI hy
        change a z = y at hz
        change a (b y) ∈ tsupport η
        rw [← hz,hLeft,hz]
        exact hy
    rw [hEq]
    exact hηc.image hB
  let f (t : T) (x : ℝ × ℝ) := ψ t (a x)
  have hF : Continuous (uncurry f) :=
    hψ.comp (continuous_fst.prodMk (hAffine.comp continuous_snd))
  have hTorus := continuousOn_compact_period_square_pullback (univ : Set T) A hA hAI
    f hF.continuousOn (fun t _ x hx => hZero t (a x) hx)
  let g : C(T × UnitAddTorus (Fin 2), ℂ) := ⟨_, continuousOn_univ.mp
    (by simpa only [univ_prod_univ] using hTorus)⟩
  exact ⟨g.curry,g.curry.continuous,fun _ _ => rfl⟩

end WP.V5.Spectral.SchulzeExact
