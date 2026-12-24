import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualZeroMarkedEndReadout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCofiniteMarkedGreenPartition
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompleteStableEndCutoff

/-! The exact marked three-end partition at zero uses the original
cofinite surface and its three width-one cusp models. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff BigOperators

namespace WP.V5.Spectral.SchulzeExact

local instance : DiscreteTopology (sourceGroup 0) := literalNormalSourceFamily.discrete 0
local instance : IsCancelSMul (sourceGroup 0) ℍ := literalNormalSourceFamily.free 0

/-- The original marked zero end model is the true cusp of each slot. -/
def actualZeroGreenEndRegion (j : Fin 3) : Set ℍ :=
  displacementRegion (originalEndpointCuspPrimitive j).val (1 / 4)

/-- At zero the original core weight, the ordinary width-one and the
newly formed marked cutoff, and the original trace use one partition. -/
theorem exists_actual_literal_zero_green_partition (e m : ℝ) (he : 0 < e) (hem : e < m)
    (hm : m < 1 / 4) :
    let Γ := sourceGroup 0
    ∃ (θ : OrbitSurface Γ → ℝ) (χ : Fin 3 → OrbitSurface Γ → ℝ),
      Continuous θ ∧ HasCompactSupport θ ∧
      (∀ j, Continuous (χ j) ∧
        tsupport (χ j) ⊆ OrbitSurface.projection Γ '' actualZeroGreenEndRegion j ∧
        ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (χ j q : ℂ)))
          UpperHalfPlane.upperHalfPlaneSet) ∧
      (∀ q, θ q ^ 2 + ∑ j, χ j q ^ 2 = 1) ∧
      (∀ (i : Fin 2) (q : OrbitSurface Γ),
        q ∈ cuspClassRegionAt Γ e (actualZeroGreenEndIndex i.castSucc) → χ i.castSucc q = 1) ∧
      (∀ (i : Fin 2) (y : ℍ),
        actualGreenEndCutoffLift (actualZeroGreenEndRegion i.castSucc)
          (χ i.castSucc) (originalOrdinaryCuspFrame 0 i • y) =
        physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e) y.im) ∧
      (∀ a t : ℝ, ∀ ha : 0 < a,
        actualGreenEndCutoffLift (actualZeroGreenEndRegion (Fin.last 2)) (χ (Fin.last 2))
          (literalPinchingWorldPoint 0 a t le_rfl ha) =
        physicalEndExteriorCutoff (-(1 / 32)) (-(1 / 64)) (-a)) ∧
      ∀ r w : ℝ, 1 < r → 1 < w → ∃ comp : Fin 3 → ℝ,
        OriginalPhysicalGreenInitialTraceReadout literalNormalSourceFamily 0 r w
          (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)) θ
          (actualZeroGreenMarkedDiagonal χ r w) comp ∧
        let B := (uniformHeight e)⁻¹
        let W := signedAreaGreenComplementWeight (-(1 / 32)) (-(1 / 64))
        let Z := unitCuspGreenComplementWeight (uniformHeight m) (uniformHeight e)
        (∑ j, comp j) = (physicalTotalCyclicGreenTail 0 (1 / 64) B W Z (r : ℂ) -
          physicalTotalCyclicGreenTail 0 (1 / 64) B W Z (w : ℂ)).re := by
  intro Γ
  classical
  let : Fintype (ParabolicCuspClass Γ) := Fintype.ofEquiv (Fin 3) actualZeroGreenEndIndex
  let E := actualZeroGreenEndIndex
  let j₀ := E (Fin.last 2)
  have hArea : OrbitSurface.area Γ univ ≠ ⊤ := zero_waist_source_area_ne_top
  obtain ⟨θ,χ,hθ,hθK,_,hχ,hMark,hOrd,hOne,hOne₀,hSq⟩ :=
    exists_actual_cofinite_marked_green_partition Γ hArea j₀ e m he hem hm
  have hDistinct (i : Fin 2) : E i.castSucc ≠ j₀ := fun h =>
    Fin.castSucc_ne_last i (E.injective h)
  have hMarkedId : j₀ = Quotient.mk (parabolicCuspSetoid Γ) originalPinchedCuspPrimitive :=
    actualZeroGreenEndIndex_marked
  have hCuspRegion (j : Fin 3) : cuspClassRegionAt Γ (1 / 4) (E j) =
      OrbitSurface.projection Γ '' actualZeroGreenEndRegion j := by
    rw [cuspClassRegionAt_representative]
    let α := originalEndpointCuspPrimitive j
    let β := cuspClassPrimitive Γ (E j)
    have h : (Quotient.mk (parabolicCuspSetoid Γ) α : ParabolicCuspClass Γ) =
        Quotient.mk (parabolicCuspSetoid Γ) β := (Quotient.out_eq (E j)).symm
    exact (cuspRegion_eq_of_conjugate_or_inverse Γ (1/4) α.val β.val
      ((parabolicCuspClass_eq_iff Γ α β).mp h)).symm
  refine ⟨θ,χ ∘ E,hθ,hθK,?_,?_,fun i q hq => hOne (E i.castSucc) (hDistinct i) q hq,?_,?_,?_⟩
  · intro j
    exact ⟨(hχ (E j)).1,(hχ (E j)).2.1.trans (hCuspRegion j).subset,(hχ (E j)).2.2⟩
  · intro q
    change θ q ^ 2 + ∑ j, χ (E j) q ^ 2 = 1
    rw [E.sum_comp (fun j => χ j q ^ 2)]
    exact hSq q
  · intro i y
    rw [actualZeroGreenEndRegion,originalEndpointCuspPrimitive,Fin.lastCases_castSucc]
    apply actual_ordinary_green_cutoff_complete_stable_height 0 i (1/4) (by norm_num)
    · rw [← actualZeroGreenEndIndex_ordinary i]
      exact hOrd _ (hDistinct i)
    · intro a ha
      have hmQ : uniformHeight (1 / 4) ≤ uniformHeight m := by
        unfold uniformHeight
        exact (one_div_lt_one_div_of_lt (mul_pos (by norm_num)
          (Real.sinh_pos_iff.mpr (he.trans hem)))
          (mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr hm) (by norm_num))).le
      have hme : uniformHeight m < uniformHeight e := by
        unfold uniformHeight
        exact one_div_lt_one_div_of_lt (by positivity)
          (mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr hem) (by norm_num))
      exact (physical_end_cutoffs_left hme (ha.trans hmQ)).1
  · intro a t ha
    rw [actualZeroGreenEndRegion,originalEndpointCuspPrimitive,Fin.lastCases_last]
    apply actual_marked_endpoint_green_cutoff_complete_stable_area (1/4) (by norm_num)
    · rw [← hMarkedId]
      exact hMark
    · intro b hb hB
      have hInv : (uniformHeight (1 / 4))⁻¹ ≤ b := by
        simpa only [inv_inv] using inv_le_inv₀ (by unfold uniformHeight; positivity :
          0 < uniformHeight (1 / 4)) (inv_pos.mpr hb) |>.mpr hB
      have hLower : (1 / 32 : ℝ) ≤ (uniformHeight (1 / 4))⁻¹ := by
        have h := Real.self_le_sinh_iff.mpr (by norm_num : 0 ≤ (1 / 4 : ℝ))
        simp only [uniformHeight,one_div,inv_inv]
        linarith
      exact (physical_end_cutoffs_left (by norm_num) (neg_le_neg (hLower.trans hInv))).1
  · intro r w hr hw
    let ε := min e (Real.arsinh (1 / 128))
    have hε₀ : 0 < Real.arsinh (1 / 128 : ℝ) := Real.arsinh_pos_iff.mpr (by norm_num)
    have hε : 0 < ε := lt_min he hε₀
    have hεQ : ε ≤ 1 / 4 := (min_le_left _ _).trans (hem.trans hm).le
    have hOne' (j : ParabolicCuspClass Γ) (q : OrbitSurface Γ)
        (hq : q ∈ cuspClassRegionAt Γ ε j) : χ j q = 1 := by
      have hMono (v : ℝ) (hv : ε ≤ v) : cuspClassRegionAt Γ ε j ⊆ cuspClassRegionAt Γ v j := by
        rw [cuspClassRegionAt_representative,cuspClassRegionAt_representative]
        apply image_mono
        intro x hx
        exact hx.trans_le (mul_le_mul_of_nonneg_left hv (by norm_num))
      by_cases h : j = j₀
      · subst j
        exact hOne₀ q (hMono _ (min_le_right _ _) hq)
      · exact hOne j h q (hMono _ (min_le_left _ _) hq)
    exact actual_zero_green_initial_readout_marked r w hr hw e m ε he hem hm hε hεQ θ χ
      hθ hθK (fun j => (hχ j).1) (fun j => (hχ j).2.1) hOne' hSq hMark hOrd

end WP.V5.Spectral.SchulzeExact
