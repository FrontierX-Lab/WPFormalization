import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompleteCutoffCoreSquare
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralGreenRetainedCompact
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenRetainedPlateaus

/-! The same physical cutoffs used in the analytic trace retain one
common actual compact lift set throughout the waist window. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped NNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification AxisClassification AxisClassification CyclicCoordinates
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Local.CoreCover
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.UniformCusps WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

private theorem actual_core_square_zero_of_one {ι : Type*} [Fintype ι]
    (t : ℝ) (χ : ι → ℝ) (i : ι) (hSq : t ^ 2 + ∑ j, χ j ^ 2 = 1)
    (hOne : χ i = 1) : t = 0 := by
  classical
  have hBound :=
    Finset.single_le_sum (f := fun j => χ j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hOne,one_pow] at hBound
  nlinarith only [sq_nonneg t,hSq,hBound]

private theorem actual_lifted_green_cutoff_descent_of_one
    (s : ℝ≥0) (V : Set ℍ) (χ : OrbitSurface (sourceGroup s) → ℝ) (x : ℍ)
    (h : actualGreenEndCutoffLift V χ x = 1) :
    χ (OrbitSurface.projection (sourceGroup s) x) = 1 := by
  by_cases hx : x ∈ V
  · simpa only [actualGreenEndCutoffLift,indicator_of_mem hx,Function.comp_apply] using h
  · simp only [actualGreenEndCutoffLift,indicator_of_notMem hx,zero_ne_one] at h

private theorem literal_marked_displacement_area_bound (s : ℝ≥0) (x : ℍ) :
    let A := literalPinchingMarkedWord s
    let d := dist x (A • x)
    literalMarkedAreaOfDisplacement s d ≤ 2 * Real.sinh (d/2) := by
  dsimp only
  by_cases h0 : s = 0
  · subst s
    have hFrame : inFrame literalPinchingEndpointFrame (literalPinchingMarkedWord 0) =
        unipotent (-1) ∨ inFrame literalPinchingEndpointFrame (literalPinchingMarkedWord 0) =
          -unipotent (-1) := Or.inr (by
          have hWord : (originalPinchedCuspPrimitive.val : SL(2, ℝ)) =
              literalPinchingMarkedWord 0 := original_marked_pinching_word_readout 0
          exact (congrArg (inFrame literalPinchingEndpointFrame) hWord).symm.trans
            original_marked_endpoint_frame_period)
    have hq := literal_endpoint_marked_areaOfDisplacement literalPinchingEndpointFrame
      (literalPinchingMarkedWord 0) (-1) (by norm_num) hFrame x
    have h := normalized_height_of_parabolic_displacement literalPinchingEndpointFrame
      (literalPinchingMarkedWord 0) (-1) (by norm_num) hFrame x
    rw [abs_neg,abs_one,div_one] at h
    have h' := congrArg Inv.inv h
    rw [uniformHeight,one_div,inv_inv,← hq] at h'
    exact h'.ge
  · have hs : 0 < s.val := by exact_mod_cast (pos_iff_ne_zero.mpr h0 : (0 : ℝ≥0) < s)
    have hA := actual_literal_positive_marked_hyperbolic s h0
    have hL := actual_literal_positive_marked_length s hs
    have he := literal_positive_marked_areaOfDisplacement s _ hA hL x
    have h := (actual_waist_scaled_transverse_displacement_bounds (literalPinchingMarkedWord s) hA x).1
    have hMul := congrArg (fun a : ℝ => a * |(coordinates (literalPinchingMarkedWord s) hA x).1|) hL
    exact he.le.trans (hMul.ge.trans h)

/-- The original compact portion of the actual common physical
partition is covered by a single compact set of original plane lifts. -/
theorem exists_actual_retained_lifts_of_complete_cutoffs
    (S : Set ℝ≥0) (hS : IsCompact S) (hS₀ : S.Nonempty)
    (θ : ∀ s : ℝ≥0, OrbitSurface (sourceGroup s) → ℝ)
    (χ : (s : ℝ≥0) → Fin 3 → OrbitSurface (sourceGroup s) → ℝ)
    (hSq : ∀ s ∈ S, ∀ q, θ s q ^ 2 + ∑ j, χ s j q ^ 2 = 1)
    (V : ℝ≥0 → Set ℍ) (A B e : ℝ) (he : 0 < e) (hB : 0 < B) (hBA : B < A)
    (hOrd : ∀ s ∈ S, ∀ i : Fin 2, ∀ q ∈ cuspClassRegionAt (sourceGroup s) e
      (Quotient.mk (parabolicCuspSetoid (sourceGroup s)) (originalOrdinaryCuspPrimitive s i)),
      χ s i.castSucc q = 1)
    (hMarkPositive : ∀ s ∈ S, ∀ hs : 0 < s.val, ∀ a t : ℝ,
      actualGreenEndCutoffLift (V s) (χ s (Fin.last 2)) (literalPositivePinchingPoint s.val hs a t) =
        physicalEndExteriorCutoff (-A) (-B) (-a))
    (hMarkZero : 0 ∈ S → ∀ a t : ℝ, ∀ ha : 0 < a,
      actualGreenEndCutoffLift (V 0) (χ 0 (Fin.last 2))
        (literalPinchingWorldPoint 0 a t le_rfl ha) = physicalEndExteriorCutoff (-A) (-B) (-a))
    (hExt : ∀ s ∈ S, ∀ hs : 0 < s.val, ∀ x ∉
      coreDomain (sourceParabolicAtWaist s.val hs).val.group,
      χ s (Fin.last 2) (OrbitSurface.projection (sourceGroup s) x) = 1) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ s ∈ S, ∀ q,
      θ s q ≠ 0 → q ∈ OrbitSurface.projection (sourceGroup s) '' K := by
  let e₀ := Real.arsinh (B/4)
  have he₀ : 0 < e₀ := Real.arsinh_pos_iff.mpr (by positivity)
  have hCore (s : ℝ≥0) (hs : s ∈ S) (hs' : 0 < s.val) (x : ℍ)
      (hx : θ s (OrbitSurface.projection (sourceGroup s) x) ≠ 0) :
      x ∈ coreDomain (sourceParabolicAtWaist s.val hs').val.group := by
    by_contra hn
    exact hx (actual_core_square_zero_of_one _ (fun i => χ s i _) (Fin.last 2)
      (hSq s hs _) (hExt s hs hs' x hn))
  have hMark (s : ℝ≥0) (hs : s ∈ S) (x : ℍ)
      (hx : θ s (OrbitSurface.projection (sourceGroup s) x) ≠ 0) :
      2*e₀ ≤ dist x (literalPinchingMarkedWord s • x) := by
    by_contra! hd
    let L := literalMarkedAreaOfDisplacement s (dist x (literalPinchingMarkedWord s • x))
    have hSin : 2*Real.sinh (dist x (literalPinchingMarkedWord s • x)/2) < B := by
      have hlt : dist x (literalPinchingMarkedWord s • x)/2 < e₀ := by linarith only [hd]
      have h := Real.sinh_lt_sinh.mpr hlt
      dsimp only [e₀] at h
      rw [Real.sinh_arsinh] at h
      linarith only [h,hB]
    have hLB : L < B := (literal_marked_displacement_area_bound s x).trans_lt hSin
    have hOne : actualGreenEndCutoffLift (V s) (χ s (Fin.last 2)) x = 1 := by
      by_cases h0 : s = 0
      · subst s
        obtain ⟨a,t,ha,hX,hRead⟩ := literal_marked_endpoint_stable_point_surjective x
        have hF : inFrame literalPinchingEndpointFrame (literalPinchingMarkedWord 0) =
            unipotent (-1) ∨ inFrame literalPinchingEndpointFrame (literalPinchingMarkedWord 0) =
              -unipotent (-1) := Or.inr (by
              have hWord : (originalPinchedCuspPrimitive.val : SL(2, ℝ)) =
                  literalPinchingMarkedWord 0 := original_marked_pinching_word_readout 0
              exact (congrArg (inFrame literalPinchingEndpointFrame) hWord).symm.trans
                original_marked_endpoint_frame_period)
        have hArea := literal_endpoint_marked_areaOfDisplacement literalPinchingEndpointFrame
          (literalPinchingMarkedWord 0) (-1) (by norm_num) hF x
        have hA' : a = L := hRead.trans hArea.symm
        rw [← hX,hMarkZero hs a t ha,hA']
        exact (physical_end_cutoffs_right (neg_lt_neg hBA) (neg_le_neg hLB.le)).1
      · have hp : 0 < s.val := by exact_mod_cast (pos_iff_ne_zero.mpr h0 : (0 : ℝ≥0) < s)
        have hC : x ∈ coreDomain (literalEffectiveCoreGroup s) := by
          rw [literal_effective_core_group_positive_eq s hp]
          exact hCore s hs hp x hx
        obtain ⟨⟨a,t⟩,hX⟩ := surjective_literal_positive_pinching_cell s hp x
        change literalPositivePinchingPoint s.val hp a t = x at hX
        have hA' : L = a := by
          obtain ⟨hRead,_⟩ := actual_positive_moving_core_area_of_displacement s hp a t (hX.symm ▸ hC)
          dsimp only [L]
          rwa [hX] at hRead
        rw [← hX,hMarkPositive s hs hp a t,← hA']
        exact (physical_end_cutoffs_right (neg_lt_neg hBA) (neg_le_neg hLB.le)).1
    exact hx (actual_core_square_zero_of_one _ (fun i => χ s i _) (Fin.last 2) (hSq s hs _)
      (actual_lifted_green_cutoff_descent_of_one s (V s) (χ s (Fin.last 2)) x hOne))
  exact exists_literal_green_retained_compact S hS hS₀ θ e e₀ he he₀
    (fun s hs x hx i => actual_retained_parabolic_displacement_lower (sourceGroup s) (θ s)
      (originalOrdinaryCuspPrimitive s i) e
      (actual_end_partition_zero_of_cusp_plateau (sourceGroup s) (θ s) (χ s) (hSq s hs)
        i.castSucc e _ (hOrd s hs i)) x hx) hMark hCore

end WP.V5.Spectral.SchulzeExact
