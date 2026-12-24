import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! On a compact portion of the undeformed exterior chart, all nearby
parameter values retain orientation and local invertibility. This applies
to the genuine blended deformations once their common chart is specified. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Set Filter ContinuousLinearMap
open scoped Topology

/-- The derivative in the physical chart coordinate alone, with the
deformation parameter held fixed. -/
def actualWPClosedExteriorChartDerivative
    {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : H × E → E) (q : H × E) : E →L[ℝ] E :=
  (fderiv ℝ F q).comp (inr ℝ H E)

/-- A compact set of genuine smooth exterior chart coordinates shares
one parameter neighborhood of positive Jacobians. The derivative is with
respect to the surface coordinate in the same chart. -/
theorem actualWPClosedExteriorUniform_positiveJacobian
    {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : H × E → E)
    {U : Set (H × E)} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    {K : Set E} (hK : IsCompact K) (hSub : ({0} : Set H) ×ˢ K ⊆ U)
    (hBase : ∀ x : E, ((0 : H), x) ∈ U → F (0, x) = x) :
    ∀ᶠ θ in 𝓝 (0 : H), ∀ x ∈ K,
      HasFDerivAt (fun y => F (θ, y)) (actualWPClosedExteriorChartDerivative F (θ, x)) x ∧
        0 < (actualWPClosedExteriorChartDerivative F (θ, x)).det := by
  let L := actualWPClosedExteriorChartDerivative F
  let D : H × E → ℝ := fun q => (L q).det
  have hLd : ContinuousOn L U := by
    exact (hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_comp continuousOn_const
  have hD : ContinuousOn D U := ContinuousLinearMap.continuous_det.comp_continuousOn hLd
  have hDerivative (q : H × E) (hq : q ∈ U) :
      HasFDerivAt (fun y => F (q.1, y)) (L q) q.2 :=
    ((hF.contDiffAt (hU.mem_nhds hq)).differentiableAt_one.hasFDerivAt).comp q.2
      (hasFDerivAt_prodMk_right q.1 q.2)
  have hD₀ (x : E) (hx : (0, x) ∈ U) : D (0, x) = 1 := by
    have hEmb : Continuous (fun y : E => ((0 : H), y)) := continuous_const.prodMk continuous_id
    have hPre : ∀ᶠ y in 𝓝 x, ((0 : H), y) ∈ U := hEmb.continuousAt (hU.mem_nhds hx)
    have hEq : (fun y : E => F (0, y)) =ᶠ[𝓝 x] fun y => y :=
      hPre.mono fun y hy => hBase y hy
    have hId := (hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq hEq
    have hL₀ : L (0, x) = ContinuousLinearMap.id ℝ E :=
      (hDerivative (0, x) hx).fderiv.symm.trans hId.fderiv
    rw [show D (0, x) = (L (0, x)).det from rfl, hL₀]
    exact LinearMap.det_id
  let V := U ∩ D ⁻¹' Ioi (0 : ℝ)
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    have hUq := hU.mem_nhds hq.1
    exact inter_mem hUq ((hD.continuousAt hUq) (isOpen_Ioi.mem_nhds hq.2))
  have hSubV : ({0} : Set H) ×ˢ K ⊆ V := by
    rintro ⟨θ, x⟩ ⟨hθ, hx⟩
    have hθ₀ : θ = 0 := hθ
    subst θ
    have hU₀ : (0, x) ∈ U := hSub ⟨rfl, hx⟩
    exact ⟨hU₀, show 0 < D (0, x) from (hD₀ x hU₀).symm ▸ Real.zero_lt_one⟩
  obtain ⟨A, B, hA, _, hA₀, hBK, hAB⟩ := generalized_tube_lemma isCompact_singleton hK hV hSubV
  filter_upwards [hA.mem_nhds (hA₀ rfl)] with θ hθ x hx
  have h := hAB (show (θ, x) ∈ A ×ˢ B from ⟨hθ, hBK hx⟩)
  exact ⟨hDerivative (θ, x) h.1, h.2⟩

end WP.V5.GenuineChildCut
