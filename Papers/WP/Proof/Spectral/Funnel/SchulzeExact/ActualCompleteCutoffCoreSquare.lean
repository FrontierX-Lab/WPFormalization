import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMovingCoreGeometry
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualLiteralCoreSquare
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralMarkedCutoffCoreReadouts

/-! The fixed ordinary and marked cutoff profiles are sufficient for
the true original compact square at positive and zero waist. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped NNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification AxisClassification WP.V5.Local.CoreCover
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Task2.CriticalMoving

theorem literal_marked_endpoint_stable_point_surjective :
    ∀ x : ℍ, ∃ (a t : ℝ) (ha : 0 < a),
      literalPinchingWorldPoint 0 a t le_rfl ha = x ∧
      a = ((literalPinchingEndpointFrame⁻¹ • x).im)⁻¹ := by
  intro x
  let P := literalPinchingEndpointFrame
  let y := P⁻¹ • x
  let a := y.im⁻¹
  let t := y.re
  have ha : 0 < a := inv_pos.mpr y.im_pos
  refine ⟨a,t,ha,?_,rfl⟩
  rw [literal_pinching_world_point_zero]
  have hY : (⟨⟨t,a⁻¹⟩,inv_pos.mpr ha⟩ : ℍ) = y := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · rfl
    · change (y.im⁻¹)⁻¹ = y.im
      exact inv_inv _
  rw [hY]
  exact smul_inv_smul _ _

set_option maxHeartbeats 1200000 in
/-- The two literal cyclic coordinate readouts and the actual squared
partition produce a jointly continuous original compact multiplier. -/
theorem continuousOn_actual_core_square_of_complete_cutoffs
    (S : Set ℝ≥0) (K : Set ℍ) (hK : IsCompact K)
    (M : ℝ≥0) (hM : ∀ s ∈ S, s ≤ M) (V : ℝ≥0 → Set ℍ)
    (θ : ∀ s : ℝ≥0, OrbitSurface (sourceGroup s) → ℝ)
    (χ : (s : ℝ≥0) → Fin 3 → OrbitSurface (sourceGroup s) → ℝ)
    (hChi : ∀ s ∈ S, Continuous (χ s (Fin.last 2)))
    (hSqu : ∀ s ∈ S, ∀ q, θ s q ^ 2 + ∑ i, χ s i q ^ 2 = 1)
    (d e m : ℝ) (he : 0 < e) (hem : e < m) (hmd : m < d)
    (hOrd : ∀ (i : Fin 2) s, s ∈ S → ∀ y : ℍ,
      actualGreenEndCutoffLift (displacementRegion (originalOrdinaryCuspPrimitive s i).val d)
        (χ s i.castSucc) (originalOrdinaryCuspFrame s i • y) =
          physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e) y.im)
    (hOrdOff : ∀ (i : Fin 2) s, s ∈ S → ∀ q ∉ OrbitSurface.projection (sourceGroup s) ''
      displacementRegion (originalOrdinaryCuspPrimitive s i).val d, χ s i.castSucc q = 0)
    (A B : ℝ) (hB : 0 < B) (hBA : B < A)
    (hMarkPositive : ∀ s ∈ S, ∀ hs : 0 < s.val, ∀ a t : ℝ,
      actualGreenEndCutoffLift (V s) (χ s (Fin.last 2)) (literalPositivePinchingPoint s.val hs a t) =
        physicalEndExteriorCutoff (-A) (-B) (-a))
    (hMarkZero : 0 ∈ S → ∀ a t : ℝ, ∀ ha : 0 < a,
      actualGreenEndCutoffLift (V 0) (χ 0 (Fin.last 2))
        (literalPinchingWorldPoint 0 a t le_rfl ha) = physicalEndExteriorCutoff (-A) (-B) (-a))
    (hMarkOff : ∀ s ∈ S, ∀ q ∉ OrbitSurface.projection (sourceGroup s) '' V s,
      χ s (Fin.last 2) q = 0)
    (hExt : ∀ s ∈ S, ∀ hs : 0 < s.val, ∀ x ∉
      coreDomain (sourceParabolicAtWaist s.val hs).val.group,
      χ s (Fin.last 2) (OrbitSurface.projection (sourceGroup s) x) = 1) :
    ContinuousOn (fun p : ℝ≥0 × ℍ => (θ p.1 (OrbitSurface.projection (sourceGroup p.1) p.2))^2)
      (S ×ˢ K) := by
  let C (s : ℝ≥0) := coreDomain (literalEffectiveCoreGroup s)
  let f := physicalEndExteriorCutoff (-A) (-B)
  have hA : 0 < A := hB.trans hBA
  have hD : 0 ≤ M.val + A := add_nonneg M.property hA.le
  have hRead (s : ℝ≥0) (hs : s ∈ S) (x : ℍ) (hx : x ∈ C s) :
      actualGreenEndCutoffLift (V s) (χ s (Fin.last 2)) x =
        f (-literalMarkedAreaOfDisplacement s (dist x (literalPinchingMarkedWord s • x))) ∧
      (f (-literalMarkedAreaOfDisplacement s (dist x (literalPinchingMarkedWord s • x))) ≠ 0 →
        dist x (literalPinchingMarkedWord s • x) ≤ M.val + A) := by
    by_cases h0 : s = 0
    · subst s
      obtain ⟨a,t,ha,hx',hArea⟩ := literal_marked_endpoint_stable_point_surjective x
      have hFrame : inFrame literalPinchingEndpointFrame (literalPinchingMarkedWord 0) =
          unipotent (-1) ∨ inFrame literalPinchingEndpointFrame (literalPinchingMarkedWord 0) =
            -unipotent (-1) := Or.inr (by
              have hWord : (originalPinchedCuspPrimitive.val : SL(2, ℝ)) =
                literalPinchingMarkedWord 0 := original_marked_pinching_word_readout 0
              exact (congrArg (inFrame literalPinchingEndpointFrame) hWord).symm.trans
                original_marked_endpoint_frame_period)
      have hLiteral := literal_endpoint_marked_areaOfDisplacement literalPinchingEndpointFrame
        (literalPinchingMarkedWord 0) (-1) (by norm_num) hFrame x
      refine ⟨(hx' ▸ hMarkZero hs a t ha).trans (congrArg f (congrArg Neg.neg (hArea.trans hLiteral.symm))),?_⟩
      intro hn
      let D := dist x (literalPinchingMarkedWord 0 • x)
      have hp : literalMarkedAreaOfDisplacement 0 D < A :=
        lt_of_not_ge (fun h => hn (physical_end_cutoffs_left (neg_lt_neg hBA) (neg_le_neg h)).1)
      have hHeight := normalized_height_of_parabolic_displacement literalPinchingEndpointFrame
        (literalPinchingMarkedWord 0) (-1) (by norm_num) hFrame x
      rw [abs_neg,abs_one,div_one] at hHeight
      have hInv := congrArg Inv.inv hHeight
      rw [uniformHeight,one_div,inv_inv,← hLiteral] at hInv
      have hD' : D/2 ≤ Real.sinh (D/2) :=
        Real.self_le_sinh_iff.mpr (div_nonneg dist_nonneg (by norm_num))
      change 2*Real.sinh (D/2) = literalMarkedAreaOfDisplacement 0 D at hInv
      change D ≤ M.val + A
      linarith only [hInv,hD',hp,M.property]
    · have hs' : 0 < s.val := by exact_mod_cast (pos_iff_ne_zero.mpr h0 : (0 : ℝ≥0) < s)
      obtain ⟨⟨a,t⟩,hX⟩ := surjective_literal_positive_pinching_cell s hs' x
      change literalPositivePinchingPoint s.val hs' a t = x at hX
      rw [← hX] at hx ⊢
      obtain ⟨hA',hDist⟩ := actual_positive_moving_core_area_of_displacement s hs' a t hx
      have hF := congrArg (fun b => f (-b)) hA'
      refine ⟨(hMarkPositive s hs hs' a t).trans hF.symm,?_⟩
      intro hn
      have hF' : f (-a) ≠ 0 := fun h => hn (hF.trans h)
      have ha : a < A := lt_of_not_ge (fun h => hF'
        (physical_end_cutoffs_left (neg_lt_neg hBA) (neg_le_neg h)).1)
      have hMs : s.val ≤ M.val := hM s hs
      exact hDist.trans (by linarith only [hMs,ha])
  refine continuousOn_actual_literal_core_square S K hK C V (fun _ _ => rfl) ?_ ?_ θ χ hChi
    hSqu d e m he hem hmd hOrd hOrdOff A B (M.val+A) hD ?_ ?_ ?_ hMarkOff ?_
  · intro s hs
    by_cases h0 : s = 0
    · subst s
      simp only [C,literal_endpoint_core_eq_univ]
      exact fun _ _ _ => mem_univ _
    · have hp : 0 < s.val := by exact_mod_cast (pos_iff_ne_zero.mpr h0 : (0 : ℝ≥0) < s)
      exact (actual_positive_moving_core_geometry s hp).1
  · intro s hs x
    by_cases h0 : s = 0
    · subst s
      simp only [C,literal_endpoint_core_eq_univ,mem_univ,not_true,iff_false]
      exact notMem_literalMovingExterior_zero x
    · have hp : 0 < s.val := by exact_mod_cast (pos_iff_ne_zero.mpr h0 : (0 : ℝ≥0) < s)
      exact (actual_positive_moving_core_geometry s hp).2.1 x
  · intro s hs x hx hV
    simpa only [actualGreenEndCutoffLift,indicator_of_mem hV,Function.comp_apply,f] using (hRead s hs x hx).1
  · intro s hs x hx hV
    simpa only [actualGreenEndCutoffLift,indicator_of_notMem hV,f] using (hRead s hs x hx).1.symm
  · intro s hs x hx
    exact (hRead s hs x hx).2
  · intro s hs x hx
    by_cases h0 : s = 0
    · subst s
      exfalso
      exact hx (by simp [C,literal_endpoint_core_eq_univ])
    · have hp : 0 < s.val := by exact_mod_cast (pos_iff_ne_zero.mpr h0 : (0 : ℝ≥0) < s)
      apply hExt s hs hp x
      simpa only [C,literal_effective_core_group_positive_eq s hp] using hx

end WP.V5.Spectral.SchulzeExact
