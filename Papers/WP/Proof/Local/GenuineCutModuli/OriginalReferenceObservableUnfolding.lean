import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientOrderedWindowAction
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceLengthCosets
import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceOrderedCutMeasurableSection
import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceOrderedCutWP
import Papers.WP.Proof.Local.GenuineCutModuli.PointwiseDecoderInvariance

/-! A measurable invariant observable on the fixed marked reference cut
has its exact original window unfolding once each actual window is read
by the corresponding inverse marking action. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) {g n r : ℕ} (hg : Stable g n)

local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "M" => (S).markingGroup
local notation "K" => MappingClass P M
local notation "L[" X "]" => chosenSourceLift (A.model g n X).surface
local instance unfoldingLiftDiscrete (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (L[X]).group :=
  source_lift_discrete (A.model g n X).surface (L[X])
local instance unfoldingLiftFree (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (L[X]).group ℍ :=
  source_lift_free (A.model g n X).surface (L[X])
local instance unfoldingMarkingAction : MulAction K (MarkedClass P) := (S).markingAction.action

local notation "A₀[" l "," a "," ha "]" =>
  cutData (l).group (prescribedNativeTuple R l a)
    (prescribedNativeTuple_simple_disjoint R l a ha).1
    (prescribedNativeTuple_simple_disjoint R l a ha).2.1
    (prescribedNativeTuple_simple_disjoint R l a ha).2.2
    (actual_reference_native_finite_area (S).reference l) (peripheralCuspClassEquiv R l P)
local notation "b[" a "]" => fun i : Fin r => (a i).deck

/-- The exact original window sum for the cut observable unfolds to
the physical cutoff on the genuine ordered cover for any labelled presentation of the reference cut. -/
theorem original_reference_shape_observable_integral_of_descriptor
    (Slices : ClassicalBorderedSlices W₀)
    (l : SL2Lift (Deck R)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : Fin r → PSLAxis R) (ha : IsSimpleCut R a)
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L[X]).group)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) β W₀ hg)
    (D : MulticurveCutData n r) (hShape : (A₀[l,a,ha]).Isomorphism D)
    (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (W : ℝ)
    (F : ∀ p : ActualPoint A hc β D W,
      PieceTuple (G := G) D (actualLengths A hc β D W p).val)
    (ψ : CutModuli (W0 := W₀) (D := D) Slices st → ℝ≥0∞)
    (f : MarkedClass P → ℝ≥0∞) (hf : Measurable f)
    (hInv : ∀ (k : referenceOrderedTupleStabilizer M (b[a])) p, f (k.val • p) = f p)
    (hAtWindow : ∀ (X : G.Moduli g n (fun _ => 0))
      (ρ : @FN.MarkedRepresentation (W₀.typeData g n hg).reference n (W₀.typeData g n hg).referencePeripheral),
      (S).moduli (FN.toUnmarkedClass ρ) = X →
      ∀ (T : PSL2) (d : Deck R ≃* Deck (SB.group g n hg X)) (H₀ : ℍ ≃ₜ ℍ),
      IsotopicToIdentity H₀ →
      (∀ e, (d e : PSL2) = T * ρ.val.hom e * T⁻¹) →
      (∀ (e : Deck R) (z : ℍ), H₀ ((e : PSL2) • z) = (d e : PSL2) • H₀ z) →
      (∀ j, ∃ e : Deck (SB.group g n hg X),
        d ((P).generator j) = e * ((S).sourceCusps X).peripheral.generator j * e⁻¹) →
      ∀ (p : ActualPoint A hc β D W) (hX : p.1 = X) (k : K),
        originalAmbientWindowReferenceWords (A.model g n X) (hc g n X)
            (SB.regularity g n hg X) (L[X]) d (hX ▸ p.2.val) =
          k • (fun i => referenceWordClass (a i).deck) →
        ψ (decode A hc β D W W₀ Slices st F p) = f (k⁻¹ • FN.toMarkedClass ρ)) :
    let C := {z : ReferenceOrderedCutCover S (b[a]) |
      ∀ i, originalReferenceOrderedCutLengths S (b[a]) z i ≤ W}
    let T := referenceOrderedCutLift S (b[a]) f hInv
    Measurable (trueShapeSum A hc β D W W₀ Slices st F ψ) ∧
      (∫⁻ X, trueShapeSum A hc β D W W₀ Slices st F ψ X ∂G.wpMeasure g n (fun _ => 0)) =
        ∫⁻ z in C, T z ∂referenceOrderedCutWP S (b[a]) := by
  classical
  let b := b[a]
  let C := {z : ReferenceOrderedCutCover S b | ∀ i, originalReferenceOrderedCutLengths S b z i ≤ W}
  let T := referenceOrderedCutLift S b f hInv
  have hC : MeasurableSet C := by
    rw [show C = ⋂ i : Fin r, {z | originalReferenceOrderedCutLengths S b z i ≤ W} by
      ext z
      simp [C]]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le ((measurable_pi_apply i).comp (measurable_originalReferenceOrderedCutLengths S b))
      measurable_const
  have hT : Measurable T := measurable_referenceOrderedCutLift S b f hInv hf
  obtain ⟨τ,_,hτ,hUnfold⟩ := referenceOrderedCutWP_lintegral S b
  obtain ⟨hMeas,hInt⟩ := hUnfold (C.indicator T) (hT.indicator hC)
  have hEq (X : G.Moduli g n (fun _ => 0)) : trueShapeSum A hc β D W W₀ Slices st F ψ X =
      ∑' c : K ⧸ referenceOrderedTupleStabilizer M b,
        C.indicator T (markedToReferenceOrderedCutCover S b (c.out⁻¹ • τ X)) := by
    obtain ⟨ρ,hρ⟩ := Quot.exists_rep (τ X)
    have hp : FN.toMarkedClass ρ = τ X := hρ
    have hX : (S).moduli (FN.toUnmarkedClass ρ) = X := (congrArg (S).q hp).trans (hτ X)
    obtain ⟨t,d,H₀,E₀,hF,hRead,hAct,_,hPeripheral,hWord₀,_⟩ :=
      exists_original_ambient_window_reference_fibre_with_marking A hc W₀ hg X l a ha β hLabels ρ hX W
    let Windows := {ω : Window (A.model g n X) r W //
      Nonempty ((descriptor (A.model g n X) (hc g n X) (L[X]) (β X) ω).Isomorphism D)}
    let Windows₀ := {ω : Window (A.model g n X) r W //
      Nonempty ((descriptor (A.model g n X) (hc g n X) (L[X]) (β X) ω).Isomorphism (A₀[l,a,ha]))}
    let changeShape : Windows ≃ Windows₀ := Equiv.subtypeEquivRight fun _ =>
      ⟨fun h => h.map (fun a' => a'.trans hShape.symm),fun h => h.map (fun a' => a'.trans hShape)⟩
    let E := changeShape.trans E₀
    have hWord (ω : Windows) :
        (E ω).val.val = originalAmbientWindowReferenceWords (A.model g n X) (hc g n X)
          (SB.regularity g n hg X) (L[X]) d ω.val := hWord₀ (changeShape ω)
    let Orbit := MulAction.orbit K (fun i => referenceWordClass (b i))
    let Bounds : Set Orbit := {u | ∀ i, originalMarkedWordLength ρ (u.val i) ≤ W}
    let e := referenceOrderedTupleOrbitEquiv M b
    let v (ω : Windows) := ψ (decode A hc β D W W₀ Slices st F ⟨X,ω⟩)
    let w (u : Orbit) : ℝ≥0∞ := if h : u ∈ Bounds then v (E.symm ⟨u,h⟩) else 0
    rw [← hp]
    calc
      _ = ∑' ω : Windows, v ω := by
        let AWin : Set (Window (A.model g n X) r W) := {ω |
          Nonempty ((descriptor (A.model g n X) (hc g n X) (L[X]) (β X) ω).Isomorphism D)}
        let vExt (ω : Window (A.model g n X) r W) : ℝ≥0∞ :=
          if h : ω ∈ AWin then v ⟨ω,h⟩ else 0
        calc
          _ = ∑' ω, AWin.indicator vExt ω := by
            unfold trueShapeSum
            apply tsum_congr
            intro ω
            by_cases h : ω ∈ AWin
            · rw [indicator_of_mem h]
              change (if h' : ω ∈ AWin then v ⟨ω,h'⟩ else 0) = _
              rfl
            · rw [indicator_of_notMem h]
              change (if h' : ω ∈ AWin then v ⟨ω,h'⟩ else 0) = 0
              simp [h]
          _ = ∑' ω : AWin, vExt ω.val := (tsum_subtype AWin vExt).symm
          _ = _ := tsum_congr fun ω => by simp [vExt,ω.property]
      _ = ∑' u : Bounds, w u.val := by
        calc
          _ = ∑' ω : Windows, w (E ω).val := tsum_congr fun ω => by
            have h := (E ω).property
            change (E ω).val ∈ Bounds at h
            simp [w,h]
          _ = _ := E.tsum_eq (fun u : Bounds => w u.val)
      _ = ∑' u : Orbit, Bounds.indicator w u := tsum_subtype _ _
      _ = ∑' c : K ⧸ referenceOrderedTupleStabilizer M b, Bounds.indicator w (e.symm c) :=
        (e.symm.tsum_eq (Bounds.indicator w)).symm
      _ = _ := by
        apply tsum_congr
        intro c
        let z := markedToReferenceOrderedCutCover S b (c.out⁻¹ • FN.toMarkedClass ρ)
        have hLen := original_reference_length_coset_readout S b ρ c
        have hc₀ : z ∈ C ↔ e.symm c ∈ Bounds := by
          change (∀ i, originalReferenceOrderedCutLengths S b z i ≤ W) ↔ _
          rw [hLen]
          rfl
        by_cases h : e.symm c ∈ Bounds
        · have hOrbit : (e.symm c).val = c.out • (fun i => referenceWordClass (b i)) :=
            (congrArg (MulAction.ofQuotientStabilizer K _) (Quotient.out_eq c)).symm
          let ω := E.symm ⟨e.symm c,h⟩
          have hWord' : originalAmbientWindowReferenceWords (A.model g n X) (hc g n X)
              (SB.regularity g n hg X) (L[X]) d ω.val =
              c.out • (fun i => referenceWordClass (a i).deck) := by
            rw [← hWord ω,E.apply_symm_apply]
            exact hOrbit
          rw [indicator_of_mem h, indicator_of_mem (hc₀.mpr h)]
          change w (e.symm c) = T z
          rw [show w (e.symm c) = v ω by simp [w,h,ω]]
          exact hAtWindow X ρ hX t d H₀ hF hRead hAct hPeripheral ⟨X,ω⟩ rfl c.out hWord'
        · rw [indicator_of_notMem h,indicator_of_notMem (fun h' => h (hc₀.mp h'))]
  rw [funext hEq]
  refine ⟨hMeas,hInt.trans ?_⟩
  exact lintegral_indicator hC T

/-- The exact original window sum for the cut observable unfolds to
the physical cutoff on the genuine ordered cover. -/
theorem original_reference_shape_observable_integral
    (Slices : ClassicalBorderedSlices W₀)
    (l : SL2Lift (Deck R)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : Fin r → PSLAxis R) (ha : IsSimpleCut R a)
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L[X]).group)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) β W₀ hg)
    (st : ∀ c, Stable ((A₀[l,a,ha]).genus c) ((A₀[l,a,ha]).boundaryCount c))
    (W : ℝ)
    (F : ∀ p : ActualPoint A hc β (A₀[l,a,ha]) W,
      PieceTuple (G := G) (A₀[l,a,ha]) (actualLengths A hc β (A₀[l,a,ha]) W p).val)
    (ψ : CutModuli (W0 := W₀) (D := A₀[l,a,ha]) Slices st → ℝ≥0∞)
    (f : MarkedClass P → ℝ≥0∞) (hf : Measurable f)
    (hInv : ∀ (k : referenceOrderedTupleStabilizer M (b[a])) p, f (k.val • p) = f p)
    (hAtWindow : ∀ (X : G.Moduli g n (fun _ => 0))
      (ρ : @FN.MarkedRepresentation (W₀.typeData g n hg).reference n (W₀.typeData g n hg).referencePeripheral),
      (S).moduli (FN.toUnmarkedClass ρ) = X →
      ∀ (T : PSL2) (d : Deck R ≃* Deck (SB.group g n hg X)) (H₀ : ℍ ≃ₜ ℍ),
      IsotopicToIdentity H₀ →
      (∀ e, (d e : PSL2) = T * ρ.val.hom e * T⁻¹) →
      (∀ (e : Deck R) (z : ℍ), H₀ ((e : PSL2) • z) = (d e : PSL2) • H₀ z) →
      (∀ j, ∃ e : Deck (SB.group g n hg X),
        d ((P).generator j) = e * ((S).sourceCusps X).peripheral.generator j * e⁻¹) →
      ∀ (p : ActualPoint A hc β (A₀[l,a,ha]) W) (hX : p.1 = X) (k : K),
        originalAmbientWindowReferenceWords (A.model g n X) (hc g n X)
            (SB.regularity g n hg X) (L[X]) d (hX ▸ p.2.val) =
          k • (fun i => referenceWordClass (a i).deck) →
        ψ (decode A hc β (A₀[l,a,ha]) W W₀ Slices st F p) = f (k⁻¹ • FN.toMarkedClass ρ)) :
    let C := {z : ReferenceOrderedCutCover S (b[a]) |
      ∀ i, originalReferenceOrderedCutLengths S (b[a]) z i ≤ W}
    let T := referenceOrderedCutLift S (b[a]) f hInv
    Measurable (trueShapeSum A hc β (A₀[l,a,ha]) W W₀ Slices st F ψ) ∧
      (∫⁻ X, trueShapeSum A hc β (A₀[l,a,ha]) W W₀ Slices st F ψ X ∂G.wpMeasure g n (fun _ => 0)) =
        ∫⁻ z in C, T z ∂referenceOrderedCutWP S (b[a]) := by
  exact original_reference_shape_observable_integral_of_descriptor A hc W₀ hg Slices l a ha β hLabels
    (A₀[l,a,ha]) (MulticurveCutData.Isomorphism.refl _) st W F ψ f hf hInv hAtWindow

end WP.V5.GenuineChildCut
