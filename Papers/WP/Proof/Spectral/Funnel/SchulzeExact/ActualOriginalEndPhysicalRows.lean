import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndCyclicArea
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPhysicalFermiCommutator
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPhysicalCuspCommutator
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.SignedPeriodReferenceKernel

/-! The fixed physical rows on the three original ends come from their
literal cyclic kernels and the actual smooth differential graph. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ContDiff NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

/-- Only the original marked slot varies its cyclic period. -/
def actualOriginalEndLength (s : ℝ≥0) (j : Fin 3) : ℝ :=
  Fin.lastCases (s : ℝ) (fun _ => 0) j

/-- The complete original physical rows vanish off the active area of
all three literal models. -/
theorem actual_original_end_kernel_off_active (s : ℝ≥0) (j : Fin 3)
    (z : ℂ) (A B C : ℝ) (J κ₁ κ₂ : ℝ → ℝ) (x y : ℝ × ℝ)
    (hx : x.1 ∉ actualOriginalEndActive s j) :
    literalPinchingCutoffKernel z (actualOriginalEndLength s j) A B C J κ₁ κ₂ (x,y) = 0 := by
  induction j using Fin.lastCases with
  | cast i =>
    rw [actualOriginalEndActive,Fin.lastCases_castSucc] at hx
    rw [actualOriginalEndLength,Fin.lastCases_castSucc]
    exact zero_literal_pinching_cutoff_kernel_inactive z A B C J κ₁ κ₂ x y (le_of_not_gt hx)
  | last =>
    by_cases h : s = 0
    · subst s
      rw [actualOriginalEndActive,Fin.lastCases_last,if_pos rfl] at hx
      rw [actualOriginalEndLength,Fin.lastCases_last,NNReal.coe_zero]
      exact zero_literal_pinching_cutoff_kernel_inactive z A B C J κ₁ κ₂ x y (le_of_not_gt hx)
    · exact (hx (by simpa only [actualOriginalEndActive,Fin.lastCases_last,if_neg h] using
        (mem_univ x.1))).elim

set_option maxHeartbeats 1250000 in
-- The axis has zero physical area, while both true cusp models use their positive half-cell.
/-- The exact model periodization reads the same physically separated
Green row for every original marked and ordinary end. -/
theorem actual_original_end_measured_green_row (s : ℝ≥0) (j : Fin 3)
    (z : ℂ) (A B C : ℝ) (hA : 0 < A) :
    let H := actualOriginalEndModel s j
    let p := actualOriginalEndPoint s j
    let U := actualOriginalEndActive s j
    let μ := literalPinchingFullArea.restrict (U ×ˢ (univ : Set ℝ))
    ∀ᵐ x ∂μ, x.1 ≤ C → ∀ᵐ y ∂μ, y.1 ∈ Icc A B →
      orbitHyperbolicGreenKernel H z (OrbitSurface.projection H (p x))
        (OrbitSurface.projection H (p y)) =
        pinchingSeparatedGreenRow z (actualOriginalEndLength s j) y.1 x.1 (y.2-x.2) := by
  intro H p U μ
  obtain ⟨P⟩ := exists_actual_original_end_cyclic_area s j
  have hU : ∀ᵐ x ∂μ, x.1 ∈ U :=
    (ae_restrict_mem (P.activeMeasurable.prod MeasurableSet.univ)).mono (fun _ hx => hx.1)
  induction j using Fin.lastCases with
  | cast i =>
    filter_upwards [hU] with x hx _
    have hx' : 0 < x.1 := by
      exact mem_Ioi.mp (by simpa only [U,actualOriginalEndActive,Fin.lastCases_castSucc] using hx)
    exact Eventually.of_forall fun y hy => by
      have hH : H = Subgroup.zpowers ((originalOrdinaryCuspPrimitive s i).val : SL(2, ℝ)) := by
        dsimp only [H,actualOriginalEndModel]
        rw [actualPositiveGreenEndGenerator,Fin.lastCases_castSucc]
      dsimp only [p]
      rw [hH,actualOriginalEndLength,Fin.lastCases_castSucc]
      simpa only [actualOriginalEndPoint,Fin.lastCases_castSucc,Function.comp_apply,Prod.mk.eta] using
        actual_literal_ordinary_measured_green_row s i z y.1 x.1 y.2 x.2 (hA.trans_le hy.1) hx'
  | last =>
    have hNull : ∀ᵐ (x : ℝ × ℝ) ∂literalPinchingFullArea, x.1 ≠ 0 := by
      unfold literalPinchingFullArea
      have h₀ : ∀ᵐ a : ℝ ∂volume, a ≠ 0 := ae_iff.mpr (by simp)
      exact (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
        (ν := volume.restrict (Ico (0 : ℝ) 1))).ae h₀
    have hNull' : ∀ᵐ (x : ℝ × ℝ) ∂μ, x.1 ≠ 0 := hNull.filter_mono (ae_mono Measure.restrict_le_self)
    filter_upwards [hU,hNull'] with x hx hx₀ _
    have hZero (hs : s = 0) : 0 < x.1 := by
      exact mem_Ioi.mp (by simpa only [U,actualOriginalEndActive,Fin.lastCases_last,if_pos hs] using hx)
    have hGH : H = Subgroup.zpowers (literalPinchingMarkedWord (s : ℝ)) := by
      dsimp only [H,actualOriginalEndModel]
      rw [actual_original_marked_end_matrix]
    exact Eventually.of_forall fun y hy => by
      dsimp only [p]
      rw [hGH,actualOriginalEndLength,Fin.lastCases_last]
      simpa only [actualOriginalEndPoint,Fin.lastCases_last,Function.comp_apply,Prod.mk.eta] using
        actual_literal_marked_measured_green_row s z y.1 x.1 y.2 x.2 (hA.trans_le hy.1) hx₀ hZero

set_option maxHeartbeats 1700000 in
-- The complete original chart gives a single smooth extension through every actual compact band.
/-- A smooth cutoff in any of the three actual models has the exact
original graph defect in the common fixed physical coordinate. -/
theorem actual_original_end_physical_commutator (s : ℝ≥0) (j : Fin 3)
    (χ : ActualPDE.Surface (actualOriginalEndModel s j) → ℂ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ)
    (A B : ℝ) (hA : 0 < A) (hBand : tsupport (deriv κ) ⊆ Icc A B)
    (hRead : ∀ x : ℝ × ℝ, x.1 ∈ actualOriginalEndActive s j →
      χ (OrbitSurface.projection (actualOriginalEndModel s j) (actualOriginalEndPoint s j x)) = (κ x.1 : ℂ))
    (u : ActualPDE.Surface (sourceGroup s) → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable (sourceGroup s) u)
    (hv : ActualPDE.IsSmoothSquareIntegrable (actualOriginalEndModel s j)
      (fun x => χ x * u (SubgroupLoops.inclusion _ _ (actual_original_end_model_le s j) x))) :
    let G := sourceGroup s
    let H := actualOriginalEndModel s j
    let hHG := actual_original_end_model_le s j
    let p := actualOriginalEndPoint s j
    let U := actualOriginalEndActive s j
    let ell := actualOriginalEndLength s j
    ∃ f : ℝ × ℝ → ℂ, ContDiff ℝ 1 f ∧
      (∀ᵐ x ∂literalPinchingBandArea A B, f x = u (OrbitSurface.projection G (p x))) ∧
      ∀ᵐ y ∂literalPinchingFullArea.restrict (U ×ˢ (univ : Set ℝ)),
        ActualPDE.positiveHyperbolicExpression H
          (fun x => χ x * u (SubgroupLoops.inclusion H G hHG x)) (p y) -
          χ (OrbitSurface.projection H (p y)) * ActualPDE.positiveHyperbolicExpression G u (p y) =
        -physicalRadialCutoffDifferential (fun a => (ell^2+a^2)*deriv κ a) (fun a => f (a,y.2)) y.1 := by
  intro G H hHG p U ell
  obtain ⟨P⟩ := exists_actual_original_end_cyclic_area s j
  have hU : ∀ᵐ x ∂literalPinchingFullArea.restrict (U ×ˢ (univ : Set ℝ)), x.1 ∈ U :=
    (ae_restrict_mem (P.activeMeasurable.prod MeasurableSet.univ)).mono (fun _ hx => hx.1)
  let Goal := ∃ f : ℝ × ℝ → ℂ, ContDiff ℝ 1 f ∧
    (∀ᵐ x ∂literalPinchingBandArea A B, f x = u (OrbitSurface.projection G (p x))) ∧
    ∀ᵐ y ∂literalPinchingFullArea.restrict (U ×ˢ (univ : Set ℝ)),
      ActualPDE.positiveHyperbolicExpression H
        (fun x => χ x * u (SubgroupLoops.inclusion H G hHG x)) (p y) -
        χ (OrbitSurface.projection H (p y)) * ActualPDE.positiveHyperbolicExpression G u (p y) =
      -physicalRadialCutoffDifferential (fun a => (ell^2+a^2)*deriv κ a) (fun a => f (a,y.2)) y.1
  change Goal
  have cusp (Q : SL(2, ℝ)) (hQ : ∀ a t : ℝ, 0 < a → p (a,t) = originalCuspPhysicalPoint Q a t)
      (hPos : U = Ioi 0) (hZero : ell = 0) : Goal := by
    dsimp only [Goal]
    have hRead' (a t : ℝ) (ha : 0 < a) :
        χ (OrbitSurface.projection H (originalCuspPhysicalPoint Q a t)) = (κ a : ℂ) := by
      rw [← hQ a t ha]
      apply hRead (a,t)
      change a ∈ U
      rw [hPos]
      exact mem_Ioi.mpr ha
    obtain ⟨f,hf,hfB,hfR⟩ := actual_cusp_graph_commutator_on_positive_area H G hHG u hu
      χ κ hκ hv Q hRead' A B hA hBand
    refine ⟨f,hf,?_,?_⟩
    · filter_upwards [literal_pinching_band_area_ae_mem_compact A B] with x hx
      rw [show p x = originalCuspPhysicalPoint Q x.1 x.2 from hQ x.1 x.2 (hA.trans_le hx.1.1)]
      exact hfB x.1 hx.1 x.2
    · filter_upwards [hU] with x hx
      have hx' : 0 < x.1 := mem_Ioi.mp (hPos ▸ hx)
      rw [hZero,show p x = originalCuspPhysicalPoint Q x.1 x.2 from hQ x.1 x.2 hx']
      exact hfR x.1 x.2 hx'
  induction j using Fin.lastCases with
  | cast i =>
    apply cusp (originalOrdinaryCuspFrame s i) _ _ _
    · intro a t ha
      simp only [p,actualOriginalEndPoint,Fin.lastCases_castSucc,literalOrdinaryMeasuredPoint,
        originalCuspPhysicalPoint]
    · rw [show U = actualOriginalEndActive s i.castSucc from rfl,actualOriginalEndActive,Fin.lastCases_castSucc]
    · rw [show ell = actualOriginalEndLength s i.castSucc from rfl,actualOriginalEndLength,Fin.lastCases_castSucc]
  | last =>
    by_cases hs : s = 0
    · have h0 : ¬ 0 < (s : ℝ) := by rw [hs]; norm_num
      have hZ : ell = 0 := by rw [show ell = actualOriginalEndLength s (Fin.last 2) from rfl,actualOriginalEndLength,Fin.lastCases_last,hs,NNReal.coe_zero]
      have hU' : U = Ioi 0 := by rw [show U = actualOriginalEndActive s (Fin.last 2) from rfl,actualOriginalEndActive,Fin.lastCases_last,if_pos hs]
      apply cusp literalPinchingEndpointFrame _ hU' hZ
      intro a t ha
      simp only [p,actualOriginalEndPoint,Fin.lastCases_last,literalMarkedMeasuredPoint,
        dite_eq_right h0,originalCuspPhysicalPoint]
    · dsimp only [Goal]
      have he : 0 < (s : ℝ) := lt_of_le_of_ne s.property (Ne.symm (by exact_mod_cast hs))
      let Q := literalPositivePinchingFermiFrame s he
      have hU' : U = univ := by rw [show U = actualOriginalEndActive s (Fin.last 2) from rfl,actualOriginalEndActive,Fin.lastCases_last,if_neg hs]
      have hLen : ell = s := by rw [show ell = actualOriginalEndLength s (Fin.last 2) from rfl,actualOriginalEndLength,Fin.lastCases_last]
      have hP (x : ℝ × ℝ) : p x = Q • fermiPoint (Real.arsinh (x.1 / s)) ((s : ℝ) * x.2) := by
        simp only [p,actualOriginalEndPoint,Fin.lastCases_last,literalMarkedMeasuredPoint,
          dite_eq_left he,literalPositivePinchingPoint,Q]
      let f (x : ℝ × ℝ) := u (OrbitSurface.projection G (p x))
      have hF : ContDiff ℝ 1 f := by
        simp only [f,hP]
        exact actual_fermi_original_physical_graph_profile G u hu Q (s : ℝ) he
      refine ⟨f,hF,Eventually.of_forall (fun _ => rfl),Eventually.of_forall (fun y => ?_)⟩
      have hRead' (a t : ℝ) : χ (OrbitSurface.projection H
          (Q • fermiPoint (Real.arsinh (a / s)) ((s : ℝ) * t))) = (κ a : ℂ) := by
        rw [← hP (a,t)]
        apply hRead (a,t)
        change a ∈ U
        rw [hU']
        exact mem_univ a
      rw [hLen,hP]
      simpa only [f,hP] using
        (actual_fermi_physical_graph_commutator H G hHG u hu χ κ hκ hv Q (s : ℝ) he hRead' y.1 y.2)

end WP.V5.Spectral.SchulzeExact
