import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPCubicFanVariation
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSourcePhysicalCuff
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPOriginalRootValences
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningTerminalFrame

/-! The positive marked opening preserves all physical cuff contractions
in the original intrinsic cubic-fan chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology ContDiff BigOperators
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.Stage1.CuspFourier
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead

variable {s : Shape} {x : Coordinates s} (hx : StrictAdmissible 0 s x)
  [inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩))]
  (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
  {A : CofiniteSurfaceGroup} {P : PeripheralSystem A.val (s.numLeaves + 2)}
  (E : Deck A.val ≃* Deck (openingOldReference R.val).val)
  (ρ : MarkedRepresentation P)

local notation "S" => R.val.cusps
local notation "o" => Fin.last (s.numLeaves + 1)
local notation "Cell" => ActualOriginQuotientFanCell S o
local notation "I" => Fin (pantsDimension 0 (s.numLeaves + 2))

omit inst in
private theorem opening_source_affine_derivative (a : FNCoordinateSpace 0 (s.numLeaves + 2))
    (i : I) (η : ℝ) : HasDerivAt
      (fun t : ℝ => (a.1,fun j => a.2 j + if j = i then η * t else 0)) (0,η • Pi.single i 1) 0 := by
  apply (hasDerivAt_const (0 : ℝ) a.1).prodMk
  apply hasDerivAt_pi.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [ite_true,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,id_eq] using
      ((hasDerivAt_id (0 : ℝ)).const_mul η).const_add (a.2 i)
  · simp only [ite_eq_right hj,Pi.smul_apply,Pi.single_eq_of_ne hj,smul_zero]
    exact (hasDerivAt_const (0 : ℝ) (a.2 j + 0))

set_option maxHeartbeats 1800000 in
-- The derivative is compared to the physical cuff and exact marked chart on all nearby strict paths.
/-- The intrinsic cubic-fan contraction applies to any strict readout
with the same lengths and equal one-cuff physical shifts as the original
source. The twist origins may vary with the lengths. -/
theorem opening_cuff_contraction_from_twist_path (hN : 2 ≤ s.numLeaves)
    (hE : ∀ d, ρ.val.hom d = (E d : PSL2)) {D : ReferencePants A P 0}
    (F : ClassicalFNCoordinates D) (f : Coordinates s → FNCoordinateSpace 0 (s.numLeaves + 2))
    (C : FNCoordinateSpace 0 (s.numLeaves + 2))
    (hRead : ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
      (T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
      (F.chart (toMarkedClass (actualFiniteWPSourceFixedMarkedShape hx hy R T E ρ hE))).val.1 =
        (f (bcFiniteForestLogLambdaRatios s y)).1)
    (hShift : ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
      (T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩) (i : I) (t : ℝ),
      (F.chart (toMarkedClass (actualFiniteWPSourceFixedMarkedShape hx hy R T E ρ hE))).val =
        ((F.chart (toMarkedClass ρ)).val.1,
          fun j => (F.chart (toMarkedClass ρ)).val.2 j + if j = i then t else 0) →
      f (bcFiniteForestLogLambdaRatios s y) =
        (C.1, fun j => C.2 j + if j = i then t else 0))
    (hF : HasStrictFDerivAt f (fderiv ℝ f (bcFiniteForestLogLambdaRatios s x))
      (bcFiniteForestLogLambdaRatios s x)) (i : I) :
    let A := fderiv ℝ f (bcFiniteForestLogLambdaRatios s x)
    ∃ (U : Coordinates s) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ A U = (0,Pi.single i 1) ∧
      ∀ v : Coordinates s, (∑ j : Fin s.numNodes,
        -2 * ((U j).1 * (v j).2 - (U j).2 * (v j).1)) = -ε * (A v).1 i := by
  intro A
  classical
  let _ : Finite Cell := actual_origin_quotient_fan_cells_finite S o
  let _ : Fintype Cell := Fintype.ofFinite _
  have h := actual_finite_wp_origin_fan_exact_valences ⟨⟨s, x⟩, hx⟩ R.val hN
  obtain ⟨hf,hArea⟩ := actual_finite_wp_labelled_lift_cofinite ⟨s, x⟩ R.val
  obtain ⟨u,j,b,ε,η,hε,hη,hu₀,hu,hPoles,hTw,hPair⟩ :=
    actual_finite_wp_source_physical_cuff_pairing hx R E ρ hE F i
  let Z := bcFiniteForestLogLambdaRatios s x
  have hU' : ∀ᶠ r in 𝓝 0, ∃ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
      (_ : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
      u r = bcFiniteForestLogLambdaRatios s y :=
    hTw.mono fun _ hr => by obtain ⟨y,hy,T,he,_⟩ := hr; exact ⟨y,hy,T,he⟩
  have hAff : (fun t => f (u t)) =ᶠ[𝓝 0]
      (fun t : ℝ => (C.1, fun j => C.2 j + if j = i then η * t else 0)) := by
    filter_upwards [hTw] with t ht
    obtain ⟨y,hy,T,he,hChart⟩ := ht
    rw [he]
    exact hShift y hy T i (η*t) hChart
  have hU : HasDerivAt u (deriv u 0) 0 := (hu.differentiableAt (by norm_num)).hasDerivAt
  have hDf : HasFDerivAt f A (u 0) := hu₀ ▸ hF.hasFDerivAt
  have hSpeed : A (deriv u 0) = (0,η • Pi.single i 1) :=
    (hDf.comp_hasDerivAt 0 hU).unique
      ((opening_source_affine_derivative C i η).congr_of_eventuallyEq hAff)
  have hSign : η * ε = 1 ∨ η * ε = -1 := by
    rcases hη with hη | hη <;> rcases hε with hε | hε <;> norm_num [hη,hε]
  refine ⟨η • deriv u 0,η * ε,hSign,?_,?_⟩
  · rw [map_smul,hSpeed,Prod.smul_mk,smul_zero,smul_smul]
    have hη₂ : η * η = 1 := by rcases hη with hη | hη <;> norm_num [hη]
    rw [hη₂,one_smul]
  intro v
  let z (t : ℝ) := Z + t • v
  have hzD : HasDerivAt z v 0 := by
    simpa only [z,one_smul,id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add Z)
  have hz₀ : z 0 = Z := by simp [z]
  have hz : ContDiffAt ℝ 1 z 0 := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  let B := bcFiniteForestLogLambdaRatios s '' {y | StrictAdmissible 0 s y}
  have hB : B ∈ 𝓝 (z 0) := (isOpen_actual_finite_shape_log_ratios s).mem_nhds
    (by rw [hz₀]; exact ⟨x,hx,rfl⟩)
  have hB' : ∀ᶠ t in 𝓝 0, z t ∈ B := hzD.continuousAt hB
  let Y (t : ℝ) : {y : Coordinates s // StrictAdmissible 0 s y} :=
    if h : z t ∈ B then ⟨Classical.choose h,(Classical.choose_spec h).1⟩ else ⟨x,hx⟩
  let T (t : ℝ) : ActualFiniteNormalizedRealization ⟨⟨s, (Y t).val⟩, (Y t).property⟩ :=
    Classical.choice (exists_actual_finite_normalized_realization _)
  have hY : ∀ᶠ t in 𝓝 0, z t = bcFiniteForestLogLambdaRatios s (Y t).val := by
    filter_upwards [hB'] with t ht
    exact (by simpa only [Y,dite_eq_left ht] using (Classical.choose_spec ht).2.symm)
  obtain ⟨l,hl,hEq⟩ := hPair Y T z hz hz₀ hY
  have hZ' : ∀ᶠ r in 𝓝 0, ∃ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
      (_ : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
      z r = bcFiniteForestLogLambdaRatios s y :=
    hY.mono fun t he => ⟨(Y t).val,(Y t).property,T t,he⟩
  have hIntrinsic := actual_finite_wp_cubic_fan_variations_pair_of_valences hx R hN h hf hArea
    j b hPoles
    u z hu hz hu₀ hz₀ hU' hZ'
  rw [hzD.deriv] at hIntrinsic
  let c := (actualFiniteShapeWordEquiv x R.val).symm (E (D.axis i).deck)
  have hLen : (fun t => (f (z t)).1 i) =ᶠ[𝓝 0]
      (fun t => physicalLength (project (actualFiniteShapeRelativeWordSL s (z t) c))) := by
    filter_upwards [hY] with t ht
    rw [ht,←hRead (Y t).val (Y t).property (T t),F.actualLength,
      actual_finite_shape_relative_word_projects s (Y t).val (Y t).property (T t).val,
      actual_finite_wp_source_fixed_marked_shape_hom]
    have he := actual_finite_common_shape_representation_word x (Y t).val R.val (T t).val c
    rw [show actualFiniteShapeWordEquiv x R.val c = E (D.axis i).deck from
      (actualFiniteShapeWordEquiv x R.val).apply_symm_apply _] at he
    exact congrArg physicalLength he
  have hFz : HasFDerivAt f A (z 0) := hz₀ ▸ hF.hasFDerivAt
  have hDl := hasDerivAt_pi.mp ((hFz.comp_hasDerivAt 0 hzD).fst) i
  have hL : (A v).1 i = l := hDl.unique (hl.congr_of_eventuallyEq hLen)
  have hScale : (∑ j : Fin s.numNodes,
      -2 * (((η • deriv u 0) j).1 * (v j).2 - ((η • deriv u 0) j).2 * (v j).1)) =
      η * ∑ j : Fin s.numNodes, -2 * (((deriv u 0) j).1 * (v j).2 -
        ((deriv u 0) j).2 * (v j).1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change -2 * ((η * (deriv u 0 j).1) * (v j).2 -
      (η * (deriv u 0 j).2) * (v j).1) = _
    ring
  rw [hScale,←hIntrinsic,hEq,hL]
  ring


set_option maxHeartbeats 2300000 in
-- The rebased cusp marking may use a different realization of the same strict shape.
/-- All centered mixed charts in the based terminal cut have the
physical signed cuff contractions of the original strict shape. -/
theorem opening_intrinsic_mixed_contractions (hN : 2 ≤ s.numLeaves)
    (hE : ∀ a, ρ.val.hom a = (E a : PSL2)) {D : ReferencePants A P 0}
    (j : I) (r : Deck A.val) (H : FN.CutComponent (D.axis j))
    (h : OpeningTerminalCut D j r H)
    (hr : E r = actualFiniteShapeWordEquiv x R.val (FreeGroup.of (.inl ())))
    (hq : E (D.axis j).deck = actualFiniteShapeWordEquiv x R.val (actualFiniteShapeTerminalWord s))
    (hH : ∀ a, a ∈ FN.componentStabilizer (D.axis j) H ↔ E a ∈ openingNonrootSubgroup x R.val)
    {d : ℝ} (hd : 0 ≤ d) {L : Fin (s.numLeaves + 2) → ℝ}
    (Y : ∀ y : {z : Coordinates s // StrictAdmissible 0 s z},
      ActualFiniteNormalizedRealization ⟨⟨s, y.val⟩, y.property⟩)
    (M : {z : Coordinates s // StrictAdmissible 0 s z} → BorderedWP.MarkedRepresentation P L)
    (hM : ∀ y a, (M y).val.hom a = (openingFoldRepresentation (Y y).val d hd).hom
        (actualFiniteCommonShapeDeckChange x y.val R.val (Y y).val (E a)))
    (F : FN.ClassicalFNCoordinates D) (G : BorderedWP.ClassicalFNCoordinates D L)
    (f : Coordinates s → FNCoordinateSpace 0 (s.numLeaves + 2))
    (hRead : ∀ y : {z : Coordinates s // StrictAdmissible 0 s z},
      let z := bcFiniteForestLogLambdaRatios s y.val
      (G.chart (BorderedWP.toMarkedClass (M y))).val = f z ∧
        HasStrictFDerivAt f (fderiv ℝ f z) z)
    (y : {z : Coordinates s // StrictAdmissible 0 s z}) (i : I) :
    let B := fderiv ℝ f (bcFiniteForestLogLambdaRatios s y.val)
    ∃ (U : Coordinates s) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ B U = (0,Pi.single i 1) ∧
      ∀ v : Coordinates s, (∑ k : Fin s.numNodes,
        -2 * ((U k).1 * (v k).2 - (U k).2 * (v k).1)) = -ε * (B v).1 i := by
  let J := E.trans (actualFiniteCommonShapeDeckChange x y.val R.val (Y y).val)
  let σ := actualFiniteWPSourceFixedMarkedShape hx y.property R (Y y) E ρ hE
  have hJ (a : Deck A.val) : σ.val.hom a = (J a : PSL2) := rfl
  have hFrame (z : {z : Coordinates s // StrictAdmissible 0 s z})
      (τ : MarkedRepresentation P) (hτ : ∀ a, τ.val.hom a =
        (actualFiniteCommonShapeDeckChange x z.val R.val (Y z).val (E a) : PSL2)) :
      OpeningTerminalFrame D j r H d τ (M z) := by
    obtain ⟨h₁,h₂,h₃⟩ := opening_marked_cut_change D j r H x z.val R.val (Y z).val E hr hq hH
    exact opening_marked_frame_of_words D j r H z.val z.property (Y z) hN τ (M z)
      (E.trans (actualFiniteCommonShapeDeckChange x z.val R.val (Y z).val)) h₁ h₂ h₃ hd hτ (hM z)
  have hy := hFrame y σ hJ
  have hz (z : Coordinates s) (hz : StrictAdmissible 0 s z)
      (T : ActualFiniteNormalizedRealization ⟨⟨s, z⟩, hz⟩) :
      OpeningTerminalFrame D j r H d (actualFiniteWPSourceFixedMarkedShape y.property hz
        (Y y) T J σ hJ) (M ⟨z,hz⟩) := by
    apply hFrame
    intro a
    rw [actual_finite_wp_source_fixed_marked_shape_hom,
      opening_common_old_shape y.val z hz (Y y).val (Y ⟨z,hz⟩).val T.val]
    simp only [J,actualFiniteCommonShapeDeckChange,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
  refine opening_cuff_contraction_from_twist_path y.property (Y y) J σ hN hJ F f
    (G.chart (BorderedWP.toMarkedClass (M y))).val ?_ ?_ (hRead y).2 i
  · intro z hz' T
    rw [←(hRead ⟨z,hz'⟩).1]
    funext u
    rw [F.actualLength,G.actualLength]
    exact opening_terminal_all_lengths D j r H h _ _ (hz z hz' T).1 u
  · intro z hz' T u t he
    rw [←(hRead ⟨z,hz'⟩).1]
    exact opening_terminal_twist_chart D j r H d h σ _ (M y) (M ⟨z,hz'⟩)
      hy (hz z hz' T) F G u t he

end WP.V5.Brownian.BC.FiniteForestGeometry
