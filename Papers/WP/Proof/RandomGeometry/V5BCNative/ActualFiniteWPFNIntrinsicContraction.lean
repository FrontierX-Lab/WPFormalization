import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPCubicFanVariation
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPPhysicalCuffPairing
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeCenteredChart

/-! The physical twist vectors contract the original constant
intrinsic cubic form against the literal marked FN length differentials. -/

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

local notation "S" => R.val.cusps
local notation "o" => Fin.last (s.numLeaves + 1)
local notation "Cell" => ActualOriginQuotientFanCell S o
local notation "I" => Fin (pantsDimension 0 (s.numLeaves + 2))

omit inst in
private theorem actual_fn_affine_twist_derivative (a : FNCoordinateSpace 0 (s.numLeaves + 2))
    (i : I) : HasDerivAt
      (fun t : ℝ => (a.1,fun j => a.2 j + if j = i then t else 0)) (0,Pi.single i 1) 0 := by
  apply (hasDerivAt_const (0 : ℝ) a.1).prodMk
  apply hasDerivAt_pi.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [ite_true,Pi.single_eq_same,id_eq] using
      (hasDerivAt_id (0 : ℝ)).const_add (a.2 i)
  · simp only [ite_eq_right hj,Pi.single_eq_of_ne hj]
    exact (hasDerivAt_const (0 : ℝ) (a.2 j + 0))

set_option maxHeartbeats 1800000 in
-- The derivative is compared to the physical cuff and exact marked chart on all nearby strict paths.
/-- Each original cuff supplies a vector with exact unit FN twist and
zero FN length variation, with the physical length contraction at every tangent. -/
theorem actual_finite_wp_intrinsic_fn_cuff_contraction_of_valences (hN : 2 ≤ s.numLeaves)
    (h : ActualOriginExactFanValences S o)
    (hf : let _ := (S).discrete; let _ := (S).free; OrbitSurface.area (S).lift.group univ ≠ ⊤)
    (hArea : let _ := (S).discrete; let _ := (S).free;
      (OrbitSurface.area (S).lift.group univ).toReal =
        2 * Real.pi * (((s.numLeaves + 2 : ℕ) : ℝ) - 2))
    {D : ReferencePants (openingOldReference R.val) (S).peripheral 0}
    (F : ClassicalFNCoordinates D) (f : Coordinates s → FNCoordinateSpace 0 (s.numLeaves + 2))
    (hRead : ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
      (T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
      (F.chart (toMarkedClass (actualFiniteCommonShapeNativeMarkedRepresentation hx hy R T))).val =
        f (bcFiniteForestLogLambdaRatios s y))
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
  let a := D.axis i
  let γ := (S).lift.equivalence.symm a.deck
  have hWord : (S).lift.equivalence γ = a.deck := (S).lift.equivalence.apply_symm_apply _
  have hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val| := by
    apply hyperbolic_of_positive_axis _ a.axis a.isometry a.period a.period_pos
    intro t
    change (QuotientGroup.mk (γ : SL(2, ℝ)) : PSL2) • a.axis t = _
    rw [(S).lift.projects γ,hWord]
    exact a.translates t
  obtain ⟨r,n,p,t,e,_⟩ :=
    actual_origin_axial_base_wall_contacts_enumerated_by_period S o hf a γ hγ hWord
  let _ : Finite (ActualOriginAxialBaseWallContacts S o a) :=
    Finite.of_injective e.symm e.symm.injective
  obtain ⟨u,j,b,ε,hε,hu₀,hu,hPoles,hTw,hPair⟩ :=
    actual_finite_wp_physical_cuff_pairing hx R o hf F i γ hγ hWord
  let Z := bcFiniteForestLogLambdaRatios s x
  let base := actualFiniteCommonShapeNativeMarkedRepresentation hx hx R R
  let C := (F.chart (toMarkedClass base)).val
  have hU' : ∀ᶠ r in 𝓝 0, ∃ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
      (_ : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
      u r = bcFiniteForestLogLambdaRatios s y :=
    hTw.mono fun _ hr => by obtain ⟨y,hy,T,he,_⟩ := hr; exact ⟨y,hy,T,he⟩
  have hAff : (fun t => f (u t)) =ᶠ[𝓝 0]
      (fun t : ℝ => (C.1,fun j => C.2 j + if j = i then t else 0)) := by
    filter_upwards [hTw] with t ht
    obtain ⟨y,hy,T,he,hChart⟩ := ht
    rw [he,←hRead y hy T]
    exact hChart
  have hU : HasDerivAt u (deriv u 0) 0 := (hu.differentiableAt (by norm_num)).hasDerivAt
  have hDf : HasFDerivAt f A (u 0) := hu₀ ▸ hF.hasFDerivAt
  refine ⟨deriv u 0,ε,hε,(hDf.comp_hasDerivAt 0 hU).unique
    ((actual_fn_affine_twist_derivative C i).congr_of_eventuallyEq hAff),?_⟩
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
  let c := (actualFiniteShapeWordEquiv x R.val).symm a.deck
  have hLen : (fun t => (f (z t)).1 i) =ᶠ[𝓝 0]
      (fun t => physicalLength (project (actualFiniteShapeRelativeWordSL s (z t) c))) := by
    filter_upwards [hY] with t ht
    rw [ht,←hRead (Y t).val (Y t).property (T t),F.actualLength,
      actual_finite_shape_relative_word_projects s (Y t).val (Y t).property (T t).val]
    have he := actual_finite_common_shape_representation_word x (Y t).val R.val (T t).val c
    rw [show actualFiniteShapeWordEquiv x R.val c = a.deck from
      (actualFiniteShapeWordEquiv x R.val).apply_symm_apply _] at he
    exact congrArg physicalLength he
  have hFz : HasFDerivAt f A (z 0) := hz₀ ▸ hF.hasFDerivAt
  have hDl := hasDerivAt_pi.mp ((hFz.comp_hasDerivAt 0 hzD).fst) i
  have hL : (A v).1 i = l := hDl.unique (hl.congr_of_eventuallyEq hLen)
  rw [←hIntrinsic,hEq,hL]

/-- The exact intrinsic cuff contractions on generic labelled original shapes. -/
theorem actual_finite_wp_intrinsic_fn_cuff_contraction (hN : 2 ≤ s.numLeaves)
    (h : ActualOriginGenericLabelledGeometry S)
    (hf : let _ := (S).discrete; let _ := (S).free; OrbitSurface.area (S).lift.group univ ≠ ⊤)
    (hArea : let _ := (S).discrete; let _ := (S).free;
      (OrbitSurface.area (S).lift.group univ).toReal =
        2 * Real.pi * (((s.numLeaves + 2 : ℕ) : ℝ) - 2))
    {D : ReferencePants (openingOldReference R.val) (S).peripheral 0}
    (F : ClassicalFNCoordinates D) (f : Coordinates s → FNCoordinateSpace 0 (s.numLeaves + 2))
    (hRead : ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
      (T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
      (F.chart (toMarkedClass (actualFiniteCommonShapeNativeMarkedRepresentation hx hy R T))).val =
        f (bcFiniteForestLogLambdaRatios s y))
    (hF : HasStrictFDerivAt f (fderiv ℝ f (bcFiniteForestLogLambdaRatios s x))
      (bcFiniteForestLogLambdaRatios s x)) (i : I) :
    let A := fderiv ℝ f (bcFiniteForestLogLambdaRatios s x)
    ∃ (U : Coordinates s) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ A U = (0,Pi.single i 1) ∧
      ∀ v : Coordinates s, (∑ j : Fin s.numNodes,
        -2 * ((U j).1 * (v j).2 - (U j).2 * (v j).1)) = -ε * (A v).1 i :=
  actual_finite_wp_intrinsic_fn_cuff_contraction_of_valences hx R hN
    (actual_origin_generic_labelled_fan_exact_valences S o h) hf hArea F f hRead hF i

end WP.V5.Brownian.BC.FiniteForestGeometry
