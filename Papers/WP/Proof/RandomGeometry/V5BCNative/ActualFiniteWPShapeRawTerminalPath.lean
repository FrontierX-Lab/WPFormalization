import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeRawTerminalInverse

/-! A nearby normalized marked family with the original signed period has a
nearby original finite shape with exactly the same marked words. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups Topology
open Set Filter
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding

set_option maxHeartbeats 600000 in
-- The same finite normed coordinate and image instances enter all the neighborhood rewrites.
/-- Every nearby independent raw vector has its original local shape parameter.
The projection, the physical sign, and the strict cell are retained together. -/
theorem exists_actual_finite_wp_raw_terminal_local_shape {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) :
    let z := bcFiniteForestLogLambdaRatios s x
    let H := actualFiniteWPRawTerminalReadout s
    ∃ (p : Bool) (G : ActualFiniteWPRawTerminalCoordinates s → Coordinates s),
      G (H z) = z ∧ DifferentiableAt ℝ G (H z) ∧
      ∀ᶠ u in 𝓝 (H z),
        ∃ y : Coordinates s, StrictAdmissible 0 s y ∧
          bcFiniteForestLogLambdaRatios s y = G u ∧ H (G u) = u ∧
          (0 < actualFiniteWPTerminalPeriodTrace s (G u) ↔ p = true) := by
  intro z H
  obtain ⟨A,hA⟩ := exists_actual_finite_wp_raw_terminal_strict_derivative x hx R
  obtain ⟨G,hDiff,hLeft⟩ := exists_actual_finite_wp_raw_terminal_smooth_left_inverse x hx R
  have hG : G (H z) = z := hLeft.self_of_nhds
  have hD : DifferentiableAt ℝ G (H z) := hDiff.differentiableAt (by norm_num)
  have hMap : map H (𝓝 z) = 𝓝 (H z) := hA.map_nhds_eq_of_equiv
  have hInv : ∀ᶠ u in 𝓝 (H z), H (G u) = u := by
    rw [←hMap,Filter.eventually_map]
    filter_upwards [hLeft] with v hv
    change G (H v) = v at hv
    rw [hv]
  obtain ⟨p,hWord⟩ := actual_finite_shape_original_terminal_relation x hx R.val
  have hTrace := actual_finite_wp_terminal_period_trace_eq z p _ hWord
  have hSign := actual_finite_wp_terminal_period_sign_eventually s z p hTrace
  have hStrict : ∀ᶠ v in 𝓝 z,
      v ∈ bcFiniteForestLogLambdaRatios s '' {y | StrictAdmissible 0 s y} :=
    (isOpen_actual_finite_shape_log_ratios s).mem_nhds ⟨x,hx,rfl⟩
  have hT : Tendsto G (𝓝 (H z)) (𝓝 (G (H z))) := hD.continuousAt
  rw [hG] at hT
  refine ⟨p,G,hG,hD,?_⟩
  filter_upwards [hT.eventually hStrict,hT.eventually hSign,hInv] with u hu hs hi
  obtain ⟨y,hy,he⟩ := hu
  exact ⟨y,hy,he,hi,hs⟩

set_option maxHeartbeats 800000 in
-- The exact raw-terminal prefix and word equalities share the dependent realization.
/-- A nearby normalized marked representation satisfying the original period
condition is literally represented by an actual strict finite shape, on all words. -/
theorem exists_eventually_actual_finite_wp_normalized_representation_realized
    {s : Shape} (x : Coordinates s) (hx : StrictAdmissible 0 s x)
    [Fintype (Vertex (.inl ⟨s, x⟩))] (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) :
    let z := bcFiniteForestLogLambdaRatios s x
    let H := actualFiniteWPRawTerminalReadout s
    ∃ (p : Bool) (G : ActualFiniteWPRawTerminalCoordinates s → Coordinates s),
      G (H z) = z ∧ DifferentiableAt ℝ G (H z) ∧
      (0 < actualFiniteWPTerminalPeriodTrace s z ↔ p = true) ∧
      ∀ᶠ u in 𝓝 (H z),
        ∃ y : Coordinates s, StrictAdmissible 0 s y ∧ bcFiniteForestLogLambdaRatios s y = G u ∧
          ∀ (rho : FreeGroup (LeafIndex s) →* SL(2, ℝ)) (t : ℝ),
            rho (FreeGroup.of (.inl ())) = leafTranslationSL →
            (∀ i : ActualFiniteWPFreeTerminal s,
              rho (FreeGroup.of (.inr i.val)) = actualFiniteWPTerminalMatrix (u i)) →
            Matrix.trace
              (rho (FreeGroup.of (.inr (actualFiniteShapeRightmostTerminal s)))).val = 2 →
            rho (actualFiniteShapePrefixWord s) *
              (if p then rho (FreeGroup.of (.inr (actualFiniteShapeRightmostTerminal s))) else
                -rho (FreeGroup.of (.inr (actualFiniteShapeRightmostTerminal s)))) *
                  leafTranslationSL = actualFiniteWPLowerUnipotent t →
            ∀ w, rho w = actualFiniteShapeRelativeWordSL s (G u) w := by
  intro z H
  obtain ⟨p,G,hG,hD,hNear⟩ := exists_actual_finite_wp_raw_terminal_local_shape x hx R
  have hSignBase := hNear.self_of_nhds
  obtain ⟨_,_,_,_,hs₀⟩ := hSignBase
  rw [hG] at hs₀
  refine ⟨p,G,hG,hD,hs₀,?_⟩
  filter_upwards [hNear] with u hu
  obtain ⟨y,hy,he,hi,hs⟩ := hu
  let _ : Fintype (Vertex (.inl (⟨s, y⟩ : FiniteTree))) := Fintype.ofFinite _
  obtain ⟨T⟩ := exists_actual_finite_normalized_realization ⟨⟨s, y⟩, hy⟩
  rw [←he] at hs
  have hW := actual_finite_wp_raw_terminal_representation_exact y hy T p hs
  change ∀ w, actualFiniteWPRawTerminalRepresentation s p
      (H (bcFiniteForestLogLambdaRatios s y)) w =
        actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s y) w at hW
  change H (G u) = u at hi
  have hP := actual_finite_wp_raw_terminal_prefix_exact y hy T
  change actualFiniteWPRawTerminalPrefix s (H (bcFiniteForestLogLambdaRatios s y)) = _ at hP
  have hP' := (congrArg (actualFiniteWPRawTerminalPrefix s) hi).symm.trans
    ((congrArg (actualFiniteWPRawTerminalPrefix s ∘ H) he).symm.trans hP)
  have hSlope : actualFiniteWPLastTerminalTraceSlope (actualFiniteWPRawTerminalPrefix s u) ≠ 0 := by
    rw [hP']
    exact actual_finite_shape_terminal_trace_slope_ne_zero y hy T
  rw [he,hi] at hW
  refine ⟨y,hy,he,?_⟩
  intro rho t hr hI hTr hPeriod w
  have hEq := actual_finite_wp_raw_terminal_rigidity s u p t rho hr hI hTr hSlope hPeriod
  exact (DFunLike.congr_fun hEq w).symm.trans (hW w)

end WP.V5.Brownian.BC.FiniteForestGeometry
