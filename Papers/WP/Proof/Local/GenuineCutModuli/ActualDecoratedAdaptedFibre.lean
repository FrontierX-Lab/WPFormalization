import Papers.WP.Proof.Local.GenuineCutModuli.ActualDecoratedTwistChart
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedParentCoordinates
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMeasuredCutChartRetainedTwist
import Papers.WP.Proof.Local.GenuineCutModuli.MeasuredChartChildFibreAction

/-! Integrate the original measured chart on each fixed length fibre
using the original ambient action, its marked child restriction and its
exact physical period kernel. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Function MeasureTheory
open scoped MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.V5.BoundaryRelabelProposal

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W)
  {g n r : ℕ} (D : MulticurveCutData n r) (stable : ∀ c, Stable (D.genus c) (D.boundaryCount c))
  {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n} (E : ReferencePants R P g)
  (C : MeasurablePhysicalFNCoordinates E (fun _ => 0)) (Z : BorderedWP.ZeroSliceIdentification P)
  (Aut : GeometricMarkingGroup P) [Countable (MappingClass P Aut)]
  (C₀ : WPSource.InversePrecompositionAction P Aut)
  (B : BorderedWP.InversePrecompositionAction P (fun _ => 0) Aut)
  (j : Fin r ↪ Fin (pantsDimension g n))
  (F₀ : MarkedClass P ≃ᵐ PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D))
  (U : MarkedClass P → MarkedParameters W D stable) (x : PositiveLengths r)

local notation "T" => referenceOrderedOrientedStabilizer Aut (fun i => E.axis (j i))
local notation "M" => MarkedClass P

local notation "Y" => CutFNPositiveChildren D
local notation "V" => Fin r → ℝ
local notation "ν" =>
  Measure.pi (fun c : Fin D.components => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c))
local notation "src" => originalAdaptedParentCoordinates E C Z
local notation "mark" ρ:max => BorderedWP.toMarkedClass ρ
local notation "P[" c "]" => pieceReference W D stable c
local notation "F[" c "]" => (Slices.typeSource _ _ (stable c)).family
local notation "L[" c "]" => cutLengthFace D x c
local notation "childGrp" c:max => MappingClass (P[c]) (W.typeData _ _ (stable c)).markingGroup
local notation "child" c:max => BorderedWP.MarkedClass (P[c]) (L[c]).val
local notation "chart" c:max => ((F[c]).coordinates (L[c]).val (L[c]).nonnegative).chart
local notation "act" c:max => (F[c]).action (L[c]).val (L[c]).nonnegative
local notation "read" p:max c:max => (chart c).symm ((F₀ p).2.2 c)
private def placeOriginalCutFibre (t : V) (y : ∀ c : Fin D.components, child c) : M :=
  F₀.symm (x,(t,fun c : Fin D.components => (chart c) (y c)))

local notation "orig" t:max y:max => placeOriginalCutFibre W Slices D stable F₀ x t y
local notation "moved" k:max ρ:max =>
  (C.chart (BorderedWP.move P _ B ((k).val.val) (mark ρ))).val
local notation "period" m:max ρ:max => ((C.chart (mark ρ)).val.1,fun d =>
  (C.chart (mark ρ)).val.2 d + ∑ i : Fin r, if j i =
    d then (m i : ℝ)*(C.chart (mark ρ)).val.1 (j i) else 0)

/-- The original fixed-length cut fibre has the full original child
orbifold measure with the actual physical twist-period factor. -/
theorem lintegral_decorated_adapted_measured_fibre
    (φ : T →* (∀ c : Fin D.components, childGrp c)) (hφ : Surjective φ)
    (hLength : ∀ p i, (F₀ p).1.val i = (src p).val.1 (j i))
    (hTwists : ∀ p i, (F₀ p).2.1 i = (src p).val.2 (j i))
    (hRead : ∀ p, (F₀ p).2.2 = actualMarkedChildCoordinates W Slices D stable (U p))
    (hRetained : ∀ p i t,
      actualMarkedChildCoordinates W Slices D stable
        (U ((src).symm (borderedFNTwistCoordinate (j i) p t))) =
        actualMarkedChildCoordinates W Slices D stable (U ((src).symm p)))
    (hPeriod : ∀ m : Fin r → ℤ, ∃ k : T, φ k = 1 ∧
      ∀ ρ : BorderedWP.MarkedRepresentation P (fun _ => 0), moved k ρ = period m ρ)
    (hKernel : ∀ k : T, φ k = 1 → ∃ m : Fin r → ℤ,
      (∀ ρ : BorderedWP.MarkedRepresentation P (fun _ => 0), moved k ρ = period m ρ) ∧
      ∀ b : T, φ b = 1 → ∀ ρ : BorderedWP.MarkedRepresentation P (fun _ => 0),
        moved b ρ = period m ρ → k = b)
    (hChild : ∀ (k : T) (t : V) (y : ∀ c : Fin D.components, child c)
        (c : Fin D.components), read (WPSource.move P C₀ k.val.val (orig t y)) c =
      BorderedWP.move (P[c]) _ (act c) (φ k c) (y c))
    (weight : M → ℝ≥0∞) (hw : Measurable weight)
    (hWeight : ∀ p : M, (∑' k : T, weight (WPSource.move P C₀ k.val.val p)) = 1)
    (f : M → ℝ≥0∞) (hf : Measurable f)
    (hi : ∀ (k : T) p, f (WPSource.move P C₀ k.val.val p) = f p) :
    (∫⁻ z : V × Y, f (F₀.symm (x,z)) * weight (F₀.symm (x,z)) ∂volume.prod ν) =
      ∫⁻ t in physicalTwistBox x, ∫⁻ y : PieceTuple (G := G) D x.val,
        f (F₀.symm (x,t,jointTwistCoordinates W Slices D stable x y)) ∂pieceWP (G :=
          G) D x.val := by
  let _ := C₀.action
  let _ (c : Fin D.components) : MulAction (childGrp c) (child c) := (act c).action
  let _ : MulAction T M := MulAction.compHom M
    ((referenceOrderedTupleStabilizer Aut (fun i => (E.axis (j i)).deck)).subtype.comp
      (referenceOrderedOrientedStabilizer Aut (fun i => E.axis (j i))).subtype)
  have hBase (k : T) (p : M) : (F₀ (k • p)).1 = (F₀ p).1 := by
    apply Subtype.ext
    funext i
    rw [hLength,hLength]
    exact original_adapted_parent_action_preserves_retained_length E C Z Aut C₀ B j k i p
  have hAt (t : V) (y : ∀ c : Fin D.components, child c) :
      F₀ (orig t y) = (x,(t,fun c : Fin D.components => (chart c) (y c))) := F₀.apply_symm_apply _
  have hScalar (k : T) (t : V) (y : ∀ c : Fin D.components, child c) (i : Fin r) (s : ℝ) :
      (F₀ (k • orig (Pi.single i s+t) y)).2.1 = Pi.single i s+(F₀ (k • orig t y)).2.1 := by
    let p := orig t y
    let z := (src).symm (borderedFNTwistCoordinate (j i) (src p) s)
    have hChart := original_measured_cut_chart_apply_retained_twist W Slices D stable
      (src) F₀ j U hLength hTwists hRead hRetained p i s
    have hz : z = orig (Pi.single i s+t) y := by
      apply F₀.injective
      rw [hAt]
      rw [hChart,hAt]
    rw [←hz]
    funext a
    change (F₀ (k • z)).2.1 a = (Pi.single i s : Fin r → ℝ) a+(F₀ (k • p)).2.1 a
    rw [hTwists,hTwists]
    have hCov := original_adapted_parent_action_commutes_retained E C Z Aut C₀ B j k i (src p) s
    change src (k • z) = borderedFNTwistCoordinate (j i) (src (k • (src).symm (src p))) s at hCov
    rw [(src).symm_apply_apply] at hCov
    rw [hCov]
    change (src (k • p)).val.2 (j a)+(if j a = j i then s else 0) = _
    by_cases h : a = i
    · subst a
      simp [add_comm]
    · simp [h,j.injective.ne h,Pi.single_eq_of_ne]
  have hShift (k : T) (m : Fin r → ℤ)
      (hm : ∀ ρ : BorderedWP.MarkedRepresentation P (fun _ => 0), moved k ρ = period m ρ) (p : M) :
      (F₀ (k • p)).2.1 = physicalTwistPeriodVector (F₀ p).1 m+(F₀ p).2.1 := by
    obtain ⟨ρ,hρ⟩ := Quot.exists_rep (Z.marked.symm p)
    have hr : mark ρ = Z.marked.symm p := hρ
    have hCore : (src (k • p)).val =
        ((src p).val.1,fun d => (src p).val.2 d +
          ∑ i : Fin r, if j i = d then (m i : ℝ)*(src p).val.1 (j i) else 0) := by
      change ((src) (WPSource.move P C₀ k.val.val p)).val = _
      have hSrc : src p = C.chart (mark ρ) := congrArg C.chart hr.symm
      rw [hSrc,original_adapted_parent_marked_move_coordinate E C Z Aut C₀ B,←hr]
      change moved k ρ = period m ρ
      exact hm ρ
    exact original_measured_cut_chart_retained_period D (src) F₀ j hLength hTwists m p (k • p) hCore
  have hChild' (k : T) (t : V) (y : ∀ c : Fin D.components, child c) :
      (fun c : Fin D.components => read (k • orig t y) c) = φ k • y :=
    funext (hChild k t y)
  have hP (m : Fin r → ℤ) : ∃ k : T, φ k = 1 ∧
      ∀ t : V, ∀ y : ∀ c : Fin D.components, child c,
        (F₀ (k • orig t y)).2.1 = physicalTwistPeriodVector x m+t := by
    obtain ⟨k,hk,hm⟩ := hPeriod m
    refine ⟨k,hk,fun t y => ?_⟩
    rw [hShift k m hm,hAt]
  have hK (k : T) (hk : φ k = 1) : ∃ m : Fin r → ℤ, ∀ b : T, φ b = 1 →
      (∀ t : V, ∀ y : ∀ c : Fin D.components, child c,
        (F₀ (b • orig t y)).2.1 = physicalTwistPeriodVector x m+t) → k = b := by
    obtain ⟨m,hm,hUniq⟩ := hKernel k hk
    refine ⟨m,fun b hb hB => ?_⟩
    let y (c : Fin D.components) : child c :=
      (chart c).symm ⟨(fun _ => 1,fun _ => 0),fun _ => by norm_num⟩
    let p := orig 0 y
    have hSame : k • p = b • p := by
      apply F₀.injective
      refine Prod.ext ((hBase k p).trans (hBase b p).symm) (Prod.ext ?_ ?_)
      · rw [hShift k m hm]
        change physicalTwistPeriodVector (F₀ (orig 0 y)).1 m+(F₀ (orig 0 y)).2.1 = _
        rw [hAt]
        exact (hB 0 y).symm
      · funext c
        apply (chart c).symm.injective
        have hkChild := congrFun (hChild' k 0 y) c
        have hbChild := congrFun (hChild' b 0 y) c
        rw [hk,one_smul] at hkChild
        rw [hb,one_smul] at hbChild
        exact hkChild.trans hbChild.symm
    obtain ⟨ρ,hρ⟩ := Quot.exists_rep (Z.marked.symm p)
    have hr : mark ρ = Z.marked.symm p := hρ
    have hAtρ : moved b ρ = moved k ρ := by
      have hs := congrArg (fun q : M => (src q).val) hSame
      change ((src) (WPSource.move P C₀ k.val.val p)).val =
        ((src) (WPSource.move P C₀ b.val.val p)).val at hs
      rw [original_adapted_parent_marked_move_coordinate E C Z Aut C₀ B,
        original_adapted_parent_marked_move_coordinate E C Z Aut C₀ B,←hr] at hs
      exact hs.symm
    exact hUniq b hb ρ (hAtρ.trans (hm ρ))
  exact lintegral_decorated_measured_chart W Slices D stable x F₀
    φ hφ hBase hChild' hScalar hP hK weight hw hWeight f hf hi

end WP.V5.GenuineChildCut
