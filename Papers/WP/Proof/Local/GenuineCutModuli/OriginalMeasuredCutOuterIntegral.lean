import Papers.WP.Proof.Local.GenuineCutModuli.MarkedCutJointCoordinates
import Papers.WP.Proof.Local.GenuineCutModuli.PositiveCutFNCoordinateProduct
import Papers.WP.Proof.Local.GenuineCutModuli.PhysicalTwistFibre

/-! Transport the original marked weighted integral to the physical
length measure after identifying its full fixed-length fibres. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements

universe u v w
variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W₀ : ClassicalWPSource SB) (J : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (hg : WP.Stable g n) (D : MulticurveCutData n r)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

local notation "S" => W₀.typeData g n hg
local notation "P" => (S).referencePeripheral
local notation "M" => MarkedClass P
local notation "μ" => markedFNMeasure (S).fn
local notation "Z" => CutFNPositiveChildren D
local notation "Y" => (Fin r → ℝ) × Z
local notation "X" => PositiveLengths r
local notation "ν" => (Measure.pi fun c : Fin D.components => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c))
local notation "υ" => (volume : Measure (Fin r → ℝ)).prod ν
local notation "Q" => CutModuli (W0 := W₀) (D := D) J st
local notation "read" U:max => markedParametersToCutModuli W₀ J D st U
local notation "chartPoint" x:max z:max => markedCutOfJointCoordinates W₀ J D st x z

/-- In the original adapted Borel chart, fixed-length disintegration
integrates on the original physical product including the window cutoff. -/
theorem lintegral_original_weighted_cut_from_physical_fibres
    (C : M ≃ᵐ X × Y) (hC : MeasurePreserving C μ (positiveLengthMeasure.prod υ))
    (U : M → MarkedParameters W₀ D st) (δ : M → (Fin r → ℝ))
    (hRead : ∀ x : M, U x = chartPoint (C x).1 (C x).2.2)
    (hLength : ∀ x : M, δ x = (C x).1.val)
    (w : M → ℝ≥0∞) (hw : Measurable w) (W : ℝ)
    (ψ : Q → ℝ≥0∞) (hψ : Measurable ψ)
    (hFibre : ∀ x : X,
      (∫⁻ p : Y, ψ (read (chartPoint x p.2)) * w (C.symm (x,p)) ∂υ) =
        (∫⁻ q : PieceTuple (G := G) D x.val, ψ ⟨x,q⟩ ∂pieceWP (G := G) D x.val) *
          ∏ i, ENNReal.ofReal (x.val i)) :
    (∫⁻ x in {x | ∀ i, δ x i ≤ W}, ψ (read (U x)) * w x ∂μ) =
      ∫⁻ x : X in {x | ∀ i, x.val i ≤ W},
        (∫⁻ q : PieceTuple (G := G) D x.val, ψ ⟨x,q⟩ ∂pieceWP (G := G) D x.val) *
          ∏ i, ENNReal.ofReal (x.val i) ∂positiveLengthMeasure := by
  let _ (c : Fin D.components) : SigmaFinite (positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by rw [positiveCoordinateMeasure_map]; infer_instance)
  let _ : SigmaFinite (positiveLengthMeasure : Measure X) := by
    refine SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable ?_
    let Pos : Set (Fin r → ℝ) := {a | ∀ i, 0 < a i}
    have hPos : MeasurableSet Pos := by
      rw [show Pos = ⋂ i : Fin r, {a : Fin r → ℝ | 0 < a i} by ext a; simp [Pos]]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
    change SigmaFinite (((volume : Measure (Fin r → ℝ)).comap (Subtype.val : Pos → _)).map Subtype.val)
    rw [map_comap_subtype_coe hPos]
    infer_instance
  let L : Set X := {x | ∀ i, x.val i ≤ W}
  let D₀ : Set (X × Y) := L ×ˢ univ
  have hL : MeasurableSet L := by
    rw [show L = ⋂ i : Fin r, {x : X | x.val i ≤ W} by ext x; simp [L]]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le ((measurable_pi_apply i).comp measurable_subtype_coe) measurable_const
  have hD₀ : MeasurableSet D₀ := hL.prod MeasurableSet.univ
  have hWindow : {x : M | ∀ i, δ x i ≤ W} = C ⁻¹' D₀ := by
    ext x
    simp [D₀,L,hLength]
  let f (p : X × Y) := ψ (read (chartPoint p.1 p.2.2)) * w (C.symm p)
  have hf : Measurable f := by
    have hU := measurable_markedCutOfJointCoordinates W₀ J D st
      (fun p : X × Y => p.1) (fun c p => p.2.2 c) measurable_fst
      (fun i => (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    exact (hψ.comp ((measurable_markedParametersToCutModuli W₀ J D st).comp hU)).mul
      (hw.comp C.symm.measurable)
  have hPoint (x : M) : ψ (read (U x)) * w x = f (C x) := by
    rw [hRead]
    simp only [f,C.symm_apply_apply]
  simp_rw [hPoint,hWindow]
  rw [(hC.restrict_preimage hD₀).lintegral_comp hf]
  change (∫⁻ p, f p ∂(positiveLengthMeasure.prod υ).restrict (L ×ˢ univ)) = _
  rw [←Measure.restrict_prod_eq_prod_univ,lintegral_prod _ hf.aemeasurable]
  exact lintegral_congr hFibre

end WP.V5.GenuineChildCut
