import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCollarSeamChoice
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiParallelCompression

/-! Simultaneous compression on the physical side of an original cuff. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped MatrixGroups UpperHalfPlane Topology
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge FreeLoops
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z

set_option maxHeartbeats 800000 in
-- The finite-cut and cyclic collar frames are definitionally related in this proof.
/-- Compress all already positioned parallels of a physical cuff together.
The positive common scaling preserves their radial order. Its motion is
supported strictly inside the piece, even when the limit is its boundary. -/
theorem finiteCut_boundary_ambient_parallel_push_proved
    (k : ConnectedComponents (boundary Γ C)) (ρ scale : ℝ)
    (hScale : 0 < scale) (hScaleLe : scale ≤ 1)
    (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (finiteCutBoundaryPeriod Δ F hs hd z hz k / 2)))
    {n : ℕ} (r phase orient : Fin n → ℝ)
    (hRadii : Function.Injective r) (hr : ∀ i, r i ≠ 0) (hInner : ∀ i, |r i| < ρ)
    (hOrient : ∀ i, orient i = 1 ∨ orient i = -1) :
    let u := finiteCutBoundaryRawAxis Δ F hs hd z hz k
    let γ := (deckEquiv Γ).symm u.deck
    let hγ := representedAxis_hyperbolic Γ u γ ((deckEquiv Γ).apply_symm_apply u.deck).symm
    let p (a θ : ℝ) := conjugator γ hγ • fermiPoint a (translationLength γ * θ)
    let U := thickening ρ (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)) ∩
      interior (imageDomain Γ C)
    (∀ i s, p (r i) (phase i + orient i * s) ∈ cutComponent Δ F z) →
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ U → A.map t x = x) ∧
      ∀ (i : Fin n) (t : unitInterval) (s : ℝ),
        A.coverLift (t, p (r i) (phase i + orient i * s)) =
          p ((1 - (1 - scale) * Real.smoothTransition t.val) * r i) (phase i + orient i * s) := by
  let u := finiteCutBoundaryRawAxis Δ F hs hd z hz k
  let γ := (deckEquiv Γ).symm u.deck
  have hDeck : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  let hγ := representedAxis_hyperbolic Γ u γ hDeck
  let p (a θ : ℝ) := conjugator γ hγ • fermiPoint a (translationLength γ * θ)
  let U := thickening ρ (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)) ∩
    interior (imageDomain Γ C)
  change (∀ i s, p (r i) (phase i + orient i * s) ∈ cutComponent Δ F z) →
    ∃ A : CompactCutIsotopy Γ C, (∀ t x, x ∉ U → A.map t x = x) ∧
      ∀ (i : Fin n) (t : unitInterval) (s : ℝ),
        A.coverLift (t, p (r i) (phase i + orient i * s)) =
          p ((1 - (1 - scale) * Real.smoothTransition t.val) * r i) (phase i + orient i * s)
  intro hStart
  have hPeriod : translationLength γ = finiteCutBoundaryPeriod Δ F hs hd z hz k :=
    (representedAxis_period_eq Γ u γ hDeck).symm
  apply exists_ambient_parallel_compression_proved Γ (primitiveLoop Γ u)
    (primitiveLoop_simple_of_period_inj Γ u (finiteCutBoundaryRawAxis_injOn Δ F hs hd z hz k))
    (primitiveLift Γ u) (fun _ => rfl) γ (primitiveLift_endpoints Γ u) hγ
    ρ scale hScale hScaleLe (hPeriod ▸ hρ) U (isOpen_thickening.inter isOpen_interior)
    inter_subset_right r phase orient hRadii hInner hOrient
  let j := boundaryComponentLift Δ F hs hd z hz k
  have hWa : range (hyperbolicAxis γ hγ) = axisLift Δ j.val.1.val j.val.2 :=
    (representedAxis_range_eq Γ u γ hγ hDeck).symm.trans
      (cutLiftAxis_range Δ j.val.1.val j.val.2)
  let a (t : ℝ) := 1 - (1 - scale) * Real.smoothTransition t
  have ha (t : ℝ) : 0 < a t ∧ a t ≤ 1 := by
    have hn : 0 ≤ 1 - scale := sub_nonneg.mpr hScaleLe
    have hle := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) hn
    have hnn := mul_nonneg hn (Real.smoothTransition.nonneg t)
    dsimp [a]
    constructor <;> linarith
  intro i t s
  let B (v : ℝ) := p (a v * r i) (phase i + orient i * s)
  have hDist (v : ℝ) : infDist (B v) (range (hyperbolicAxis γ hγ)) = |a v * r i| :=
    conjugated_fermi_axis_distance γ hγ _ _ _
  have hSmall (v : ℝ) : |a v * r i| < ρ := by
    rw [abs_mul, abs_of_pos (ha v).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha v).2).trans_lt (hInner i)
  have hOpenCut (v : ℝ) : B v ∈ cutOpen Δ F := by
    let e := actualCutLiftFermiChart Δ j.val.1.val j.val.2
    have hrad : |(e (B v)).1| = |a v * r i| := by
      rw [← actual_lift_distance_Fermi, ← hWa, hDist]
    rw [← e.symm_apply_apply (B v), actualCutLiftFermiChart_symm]
    apply (cutOpen_invariant Δ F j.val.2 _).mpr
    apply actual_class_collar_side_mem_cutOpen Δ F hs hd j.val.1.val j.val.1.property
    · exact hrad ▸ (hSmall v).trans_le hρ
    · exact fun h0 => (abs_ne_zero.mpr (mul_ne_zero (ha v).1.ne' (hr i)))
        (hrad.symm.trans (by rw [h0, abs_zero]))
  have hCont : Continuous B := by
    have hRad : Continuous fun v : ℝ => a v * r i := by
      dsimp [a]
      fun_prop
    let θ := translationLength γ * (phase i + orient i * s)
    have hPair : Continuous fun v : ℝ => (a v * r i, θ) :=
      hRad.prodMk continuous_const
    exact (continuous_const_smul (conjugator γ hγ)).comp
      (fermiChart.symm.continuous.comp hPair)
  have hBase : B 0 ∈ cutComponent Δ F z := by
    simpa only [B, a, Real.smoothTransition.zero, mul_zero, sub_zero, one_mul] using hStart i s
  have hB : range B ⊆ cutComponent Δ F z := by
    rw [cutComponent_eq_of_mem Δ F z (B 0) hBase]
    exact (isPreconnected_range hCont).subset_connectedComponentIn (mem_range_self 0)
      (range_subset_iff.mpr hOpenCut)
  change OrbitSurface.projection Γ (B t) ∈ U
  refine ⟨?_, ?_⟩
  · apply (mem_thickening_iff_infDist_lt ((range_nonempty (hyperbolicAxis γ hγ)).image _)).mpr
    change _ ∈ {x | infDist x (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)) < ρ}
    rw [← projection_image_metric_tube Γ _ (range_nonempty (hyperbolicAxis γ hγ)) ρ]
    refine ⟨B t, ?_, rfl⟩
    change infDist (B t) (range (hyperbolicAxis γ hγ)) < ρ
    rw [hDist]
    exact hSmall t
  · change B t ∈ OrbitSurface.projection Γ ⁻¹' interior (imageDomain Γ C)
    rw [preimage_interior Γ C (pieceDomain_invariant Δ F z),
      pieceDomain_interior_eq_component Δ F z hz]
    exact hB (mem_range_self t)

set_option maxHeartbeats 800000 in
set_option linter.unusedVariables false in
/-- Compress all already positioned parallels of a physical cuff together.
The positive common scaling preserves their radial order. Its motion is
supported strictly inside the piece, even when the limit is its boundary. -/
theorem finiteCut_boundary_ambient_parallel_push
    (hExtend : SmoothMulticurveIsotopyExtension Γ C)
    (k : ConnectedComponents (boundary Γ C)) (ρ scale : ℝ)
    (hScale : 0 < scale) (hScaleLe : scale ≤ 1)
    (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (finiteCutBoundaryPeriod Δ F hs hd z hz k / 2)))
    {n : ℕ} (r phase orient : Fin n → ℝ)
    (hRadii : Function.Injective r) (hr : ∀ i, r i ≠ 0) (hInner : ∀ i, |r i| < ρ)
    (hOrient : ∀ i, orient i = 1 ∨ orient i = -1) :
    let u := finiteCutBoundaryRawAxis Δ F hs hd z hz k
    let γ := (deckEquiv Γ).symm u.deck
    let hγ := representedAxis_hyperbolic Γ u γ ((deckEquiv Γ).apply_symm_apply u.deck).symm
    let p (a θ : ℝ) := conjugator γ hγ • fermiPoint a (translationLength γ * θ)
    let U := thickening ρ (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)) ∩
      interior (imageDomain Γ C)
    (∀ i s, p (r i) (phase i + orient i * s) ∈ cutComponent Δ F z) →
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ U → A.map t x = x) ∧
      ∀ (i : Fin n) (t : unitInterval) (s : ℝ),
        A.coverLift (t, p (r i) (phase i + orient i * s)) =
          p ((1 - (1 - scale) * Real.smoothTransition t.val) * r i) (phase i + orient i * s) := by
  clear hExtend
  exact finiteCut_boundary_ambient_parallel_push_proved Δ F hs hd z hz k ρ scale
    hScale hScaleLe hρ r phase orient hRadii hr hInner hOrient

end WP.Spectral.RelativeGeodesic
