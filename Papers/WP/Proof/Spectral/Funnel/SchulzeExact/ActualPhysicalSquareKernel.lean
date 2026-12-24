import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CompactFourierKernelContinuity
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralChartCutoffOperator

/-! The original quotient kernel with physical cutoffs is continuous
on the measured periodic square, including both seams. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set UnitAddTorus
open scoped MatrixGroups UpperHalfPlane ContDiff ComplexConjugate
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel

namespace WP.V5.Spectral.SchulzeExact

private abbrev Square := UnitAddTorus (Fin 2)

private abbrev Cell : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioc 0 1

private theorem continuous_compact_period_square_pair
    (A : Set (ℝ × ℝ)) (hA : IsCompact A) (hAS : A ⊆ Ioo 0 1 ×ˢ Ioo 0 1)
    (f : (ℝ × ℝ) → (ℝ × ℝ) → ℂ)
    (hF : ContinuousOn (Function.uncurry f) (Cell ×ˢ Cell))
    (hZeroL : ∀ x y, x ∉ A → f x y = 0) (hZeroR : ∀ x y, y ∉ A → f x y = 0) :
    Continuous (fun xy : Square × Square =>
      f (compactTorusSquareReadout xy.1) (compactTorusSquareReadout xy.2)) := by
  have hOne := continuousOn_compact_period_square_pullback Cell A hA hAS f hF
    (fun x _ y hy => hZeroR x y hy)
  let g (y : Square) (x : ℝ × ℝ) := f x (compactTorusSquareReadout y)
  have hSwap : ContinuousOn (Function.uncurry g) (univ ×ˢ Cell) := by
    change ContinuousOn ((fun xy : (ℝ × ℝ) × Square => f xy.1
      (compactTorusSquareReadout xy.2)) ∘ Prod.swap) (univ ×ˢ Cell)
    exact hOne.comp continuous_swap.continuousOn (fun _ hx => ⟨hx.2,hx.1⟩)
  have hTwo := continuousOn_compact_period_square_pullback (univ : Set Square) A hA hAS g hSwap
    (fun y _ x hx => hZeroL x (compactTorusSquareReadout y) hx)
  have hRev : Continuous (fun xy : Square × Square =>
      f (compactTorusSquareReadout xy.2) (compactTorusSquareReadout xy.1)) :=
    continuousOn_univ.mp (by simpa only [univ_prod_univ] using hTwo)
  exact hRev.comp continuous_swap

private theorem continuous_affine_physical_square (c : ℂ) (δ : ℝ) :
    Continuous (affinePhysicalSquare c δ) :=
  (continuous_const.add ((continuous_fst.const_mul δ).smul continuous_const)).add
    ((continuous_snd.const_mul δ).smul continuous_const)

private theorem continuousOn_original_affine_projection
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : ℂ) (δ : ℝ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet) :
    ContinuousOn (fun x => OrbitSurface.projection Γ
      (UpperHalfPlane.ofComplex (affinePhysicalSquare c δ x))) Cell := by
  let a := affinePhysicalSquare c δ
  let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
  intro x hx
  have hY : 0 < (a x).im := hUpper ⟨x,hx,rfl⟩
  have hCont : ContinuousAt q (a x) :=
    (OrbitSurface.continuous_projection Γ).continuousAt.comp
      (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ∞ω)) hY).continuousAt
  have hxC : ContinuousAt (q ∘ a) x :=
    hCont.comp (continuous_affine_physical_square c δ).continuousAt
  exact hxC.continuousWithinAt

set_option maxHeartbeats 950000 in
-- The proof uses both the actual quotient chart and two periodic readouts.
/-- An original quotient kernel supported strictly inside the physical
square gives a continuous weighted kernel on both Fourier variables. -/
theorem continuous_actual_weighted_physical_square_kernel
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (η : ℂ → ℂ) (hη : Continuous η) (hηc : HasCompactSupport η)
    (hηI : tsupport η ⊆ affinePhysicalSquare c δ '' (Ioo 0 1 ×ˢ Ioo 0 1))
    (K : ActualPDE.Surface Γ → ActualPDE.Surface Γ → ℂ)
    (hK : Continuous (Function.uncurry K)) (W : C(UnitAddTorus (Fin 2), ℂ)) :
    let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
    let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
    Continuous (fun xy : UnitAddTorus (Fin 2) × UnitAddTorus (Fin 2) =>
      W xy.1 * η (p xy.1) * K (q (p xy.1)) (q (p xy.2)) * conj (η (p xy.2))) := by
  let a := affinePhysicalSquare c δ
  let b (z : ℂ) := ((z.re-c.re)/δ,(z.im-c.im)/δ)
  let A := a ⁻¹' tsupport η
  let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
  let P (x : ℝ × ℝ) := q (a x)
  let f (x y : ℝ × ℝ) := η (a x) * K (P x) (P y) * conj (η (a y))
  have hB : Continuous b :=
    ((Complex.continuous_re.sub continuous_const).div_const _).prodMk
      ((Complex.continuous_im.sub continuous_const).div_const _)
  have hA₀ : Continuous a := continuous_affine_physical_square c δ
  have hLeft (x : ℝ × ℝ) : b (a x) = x := by
    have hR : (a x).re = c.re + δ*x.1 := by
      simp only [a,affinePhysicalSquare,Complex.add_re,Complex.smul_re,Complex.one_re,
        Complex.I_re,smul_eq_mul,mul_one,mul_zero,add_zero]
    have hI : (a x).im = c.im + δ*x.2 := by
      simp only [a,affinePhysicalSquare,Complex.add_im,Complex.smul_im,Complex.one_im,
        Complex.I_im,smul_eq_mul,mul_zero,mul_one,add_zero]
    change (((a x).re-c.re)/δ,((a x).im-c.im)/δ) = _
    rw [hR,hI,add_sub_cancel_left,add_sub_cancel_left,
      mul_div_cancel_left₀ _ hδ.ne',mul_div_cancel_left₀ _ hδ.ne']
  have hAS : A ⊆ Ioo 0 1 ×ˢ Ioo 0 1 := by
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
  have hP : ContinuousOn P Cell := continuousOn_original_affine_projection Γ c δ hUpper
  have hFst : MapsTo (Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) (Cell ×ˢ Cell) Cell :=
    fun _ hx => hx.1
  have hSnd : MapsTo (Prod.snd : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) (Cell ×ˢ Cell) Cell :=
    fun _ hx => hx.2
  have hPP : ContinuousOn (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => (P xy.1,P xy.2)) (Cell ×ˢ Cell) :=
    (hP.comp continuous_fst.continuousOn hFst).prodMk
      (hP.comp continuous_snd.continuousOn hSnd)
  have hF : ContinuousOn (Function.uncurry f) (Cell ×ˢ Cell) :=
    (((hη.comp hA₀).comp continuous_fst).continuousOn.mul
      (hK.comp_continuousOn hPP)).mul
      ((Complex.continuous_conj.comp (hη.comp hA₀)).comp continuous_snd).continuousOn
  have hZeroR (x y : ℝ × ℝ) (hy : y ∉ A) : f x y = 0 := by
    change a y ∉ tsupport η at hy
    simp only [f,image_eq_zero_of_notMem_tsupport hy,map_zero,mul_zero]
  have hZeroL (x y : ℝ × ℝ) (hx : x ∉ A) : f x y = 0 := by
    change a x ∉ tsupport η at hx
    simp only [f,image_eq_zero_of_notMem_tsupport hx,zero_mul]
  have hFinal := continuous_compact_period_square_pair A hA hAS f hF hZeroL hZeroR
  apply ((W.continuous.comp continuous_fst).mul hFinal).congr
  intro xy
  change W xy.1 * f (compactTorusSquareReadout xy.1) (compactTorusSquareReadout xy.2) = _
  simp only [f,P,a,q,Function.comp_apply,mul_assoc]

end WP.V5.Spectral.SchulzeExact
