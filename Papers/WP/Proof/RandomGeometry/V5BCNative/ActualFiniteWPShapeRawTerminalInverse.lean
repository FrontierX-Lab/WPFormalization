import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeRawTerminalCoordinates
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeCubicLambdas
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPCubicCoordinateIndex
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Original cusp traces give a smooth left inverse of the raw terminal
coordinates. The exact number of terminals then gives the local open chart
by the finite-dimensional inverse function theorem. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups ContDiff Topology
open Set Filter
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding CyclicReroot

private def rawCubicLambdaSquare (s : Shape) (p : Bool) (u : ActualFiniteWPRawTerminalCoordinates s)
    (w : Fin 3 → FreeGroup (LeafIndex s)) (j : Fin 3) : ℝ :=
  actualOriginUnitLambdaSquareTrace (actualFiniteWPRawTerminalRepresentation s p u (w j))
    (actualFiniteWPRawTerminalRepresentation s p u (w (j+1)))

private def rawCubicReadout (s : Shape) (p : Bool)
    (w : CubicIndex s → Fin 3 → FreeGroup (LeafIndex s))
    (u : ActualFiniteWPRawTerminalCoordinates s) : Coordinates s := fun i =>
  let c := (actualFiniteCubicCoordinateEquiv s).symm i
  let L j := Real.log (Real.sqrt (rawCubicLambdaSquare s p u (w c) j))
  (L 1-L 0,L 2-L 0)

private theorem rawCubicReadout_contDiffAt (s : Shape) (p : Bool)
    (w : CubicIndex s → Fin 3 → FreeGroup (LeafIndex s))
    (u : ActualFiniteWPRawTerminalCoordinates s)
    (hSlope : actualFiniteWPLastTerminalTraceSlope (actualFiniteWPRawTerminalPrefix s u) ≠ 0)
    (hPositive : ∀ c j, 0 < rawCubicLambdaSquare s p u (w c) j) :
    ContDiffAt ℝ 1 (rawCubicReadout s p w) u := by
  apply contDiffAt_pi.mpr
  intro i
  let c := (actualFiniteCubicCoordinateEquiv s).symm i
  have h (j : Fin 3) : ContDiffAt ℝ 1 (fun v =>
      Real.log (Real.sqrt (rawCubicLambdaSquare s p v (w c) j))) u := by
    have hSquare : ContDiffAt ℝ 1 (fun v => rawCubicLambdaSquare s p v (w c) j) u :=
      contDiffAt_actual_origin_unit_lambda_square_trace u _ _
        (contDiffAt_actual_finite_wp_raw_representation_word s u p hSlope (w c j))
        (contDiffAt_actual_finite_wp_raw_representation_word s u p hSlope (w c (j+1)))
    exact (hSquare.sqrt (hPositive c j).ne').log (Real.sqrt_pos.mpr (hPositive c j)).ne'
  exact ((h 1).sub (h 0)).prodMk ((h 2).sub (h 0))

/-- The square ambient raw-coordinate readout has a genuine smooth left inverse
on a full open neighborhood of the original strict coordinates. -/
theorem exists_actual_finite_wp_raw_terminal_smooth_left_inverse {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) :
    let z := bcFiniteForestLogLambdaRatios s x
    let H := actualFiniteWPRawTerminalReadout s
    ∃ K : ActualFiniteWPRawTerminalCoordinates s → Coordinates s,
      ContDiffAt ℝ 1 K (H z) ∧ (K ∘ H) =ᶠ[𝓝 z] id := by
  intro z H
  classical
  obtain ⟨p,hWord⟩ := actual_finite_shape_original_terminal_relation x hx R.val
  have hTrace := actual_finite_wp_terminal_period_trace_eq z p _ hWord
  have hSign := actual_finite_wp_terminal_period_sign_eventually s z p hTrace
  have hRead (c : CubicIndex s) := actual_finite_shape_cubic_ratios_from_positive_fixed_words hx R c
  choose d hd using hRead
  let w (c : CubicIndex s) (j : Fin 3) :=
    d c j * actualFiniteShapePeripheralWord R.val (Fin.last (s.numLeaves+1)) * (d c j)⁻¹
  refine ⟨rawCubicReadout s p w,?_,?_⟩
  · have hSlope : actualFiniteWPLastTerminalTraceSlope
        (actualFiniteWPRawTerminalPrefix s (H z)) ≠ 0 := by
      have he := actual_finite_wp_raw_terminal_prefix_exact x hx R
      change actualFiniteWPRawTerminalPrefix s (H z) = _ at he
      rw [he]
      exact actual_finite_shape_terminal_trace_slope_ne_zero x hx R
    apply rawCubicReadout_contDiffAt s p w (H z) hSlope
    intro c j
    have hExact := actual_finite_wp_raw_terminal_representation_exact x hx R p hSign.self_of_nhds
    have hE (v : FreeGroup (LeafIndex s)) :
        actualFiniteWPRawTerminalRepresentation s p (H z) v =
          actualFiniteShapeRelativeWordSL s z v := hExact v
    simpa only [rawCubicLambdaSquare,hE,w,z] using (hd c x hx R).2 j
  · have hStrict : ∀ᶠ v in 𝓝 z,
        v ∈ bcFiniteForestLogLambdaRatios s '' {y | StrictAdmissible 0 s y} :=
      (isOpen_actual_finite_shape_log_ratios s).mem_nhds ⟨x,hx,rfl⟩
    filter_upwards [hStrict,hSign] with v hv hp
    obtain ⟨y,hy,rfl⟩ := hv
    let _ : Fintype (Vertex (.inl (⟨s, y⟩ : FiniteTree))) := Fintype.ofFinite _
    obtain ⟨T⟩ := exists_actual_finite_normalized_realization ⟨⟨s, y⟩, hy⟩
    have hE (a : FreeGroup (LeafIndex s)) : actualFiniteWPRawTerminalRepresentation s p
        (H (bcFiniteForestLogLambdaRatios s y)) a =
          actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s y) a :=
      actual_finite_wp_raw_terminal_representation_exact y hy T p hp a
    funext i
    let c := (actualFiniteCubicCoordinateEquiv s).symm i
    have hc := hd c y hy T
    rw [actual_finite_cubic_angles_coordinate,Equiv.apply_symm_apply] at hc
    change (rawCubicReadout s p w (H (bcFiniteForestLogLambdaRatios s y))) i =
      bcAngleLogLambdaRatios (y i)
    simpa only [rawCubicReadout,rawCubicLambdaSquare,hE,actualFiniteShapeUnitLogLambda,c,w]
      using hc.1.symm

private theorem actual_finite_wp_raw_terminal_finrank (s : Shape) :
    Module.finrank ℝ (Coordinates s) =
      Module.finrank ℝ (ActualFiniteWPRawTerminalCoordinates s) := by
  change Module.finrank ℝ (Fin s.numNodes → ℝ × ℝ) =
    Module.finrank ℝ (ActualFiniteWPFreeTerminal s → ℝ × ℝ)
  rw [Module.finrank_pi_fintype,Module.finrank_pi_fintype,Finset.sum_const,
    Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_fin,
    ←Nat.card_eq_fintype_card,actual_finite_wp_free_terminal_card]

/-- The original raw terminal readout has an invertible strict derivative in the
actual complete relative log-ratio domain. -/
theorem exists_actual_finite_wp_raw_terminal_strict_derivative {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) :
    ∃ A : Coordinates s ≃L[ℝ] ActualFiniteWPRawTerminalCoordinates s,
      HasStrictFDerivAt (actualFiniteWPRawTerminalReadout s) A.toContinuousLinearMap
        (bcFiniteForestLogLambdaRatios s x) := by
  let z := bcFiniteForestLogLambdaRatios s x
  let H := actualFiniteWPRawTerminalReadout s
  obtain ⟨K,hK,hKH⟩ := exists_actual_finite_wp_raw_terminal_smooth_left_inverse x hx R
  have hH := contDiffAt_actual_finite_wp_raw_terminal_readout x hx R
  let A := fderiv ℝ H z
  let B := fderiv ℝ K (H z)
  have hA : HasStrictFDerivAt H A z := hH.hasStrictFDerivAt (by norm_num)
  have hB : HasFDerivAt K B (H z) := (hK.differentiableAt (by norm_num)).hasFDerivAt
  have hComp : HasFDerivAt (K ∘ H) (B.comp A) z := hB.comp z hA.hasFDerivAt
  have hId := (hasFDerivAt_id (𝕜 := ℝ) z).congr_of_eventuallyEq hKH
  have hInv : B.comp A = ContinuousLinearMap.id ℝ (Coordinates s) := hComp.unique hId
  have hI : Function.Injective A := by
    have hLeft : Function.LeftInverse B A := fun v => DFunLike.congr_fun hInv v
    exact hLeft.injective
  let E := LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hI
    (actual_finite_wp_raw_terminal_finrank s)
  let F := E.toContinuousLinearEquiv
  refine ⟨F,?_⟩
  convert hA using 1
  apply ContinuousLinearMap.ext
  intro v
  exact DFunLike.congr_fun (LinearEquiv.coe_ofInjectiveOfFinrankEq A.toLinearMap hI
    (actual_finite_wp_raw_terminal_finrank s)) v

/-- Every sufficiently nearby raw terminal vector is attained by an actual strict
shape with its original labelled and oriented development. -/
theorem eventually_actual_finite_wp_raw_terminals_realized {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) :
    let z := bcFiniteForestLogLambdaRatios s x
    let H := actualFiniteWPRawTerminalReadout s
    ∀ᶠ u in 𝓝 (H z), ∃ y : Coordinates s, StrictAdmissible 0 s y ∧
      H (bcFiniteForestLogLambdaRatios s y) = u := by
  intro z H
  obtain ⟨A,hA⟩ := exists_actual_finite_wp_raw_terminal_strict_derivative x hx R
  have hO := isOpen_actual_finite_shape_log_ratios s
  have hN : ∀ᶠ v in 𝓝 z, v ∈ bcFiniteForestLogLambdaRatios s '' {y | StrictAdmissible 0 s y} :=
    hO.mem_nhds ⟨x,hx,rfl⟩
  have hMap : map H (𝓝 z) = 𝓝 (H z) := hA.map_nhds_eq_of_equiv
  rw [←hMap,Filter.eventually_map]
  filter_upwards [hN] with v hv
  obtain ⟨y,hy,rfl⟩ := hv
  exact ⟨y,hy,rfl⟩

end WP.V5.Brownian.BC.FiniteForestGeometry
