import Papers.WP.Proof.Local.GenuineCutModuli.PhysicalTwistFibre

/-! Integrate the exact original child WP fibre and physical twist intervals
over the bounded positive region of the original cuff lengths. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Joint

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W₀ : ClassicalWPSource SB) (S : ClassicalBorderedSlices W₀)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

/-- The exact physical twist factor in the original child-cut integral. -/
theorem lintegral_originalPhysicalTwistBox (W : ℝ)
    (ψ : CutModuli (W0 := W₀) (D := D) S st → ℝ≥0∞) (hψ : Measurable ψ) :
    (∫⁻ x : PositiveLengths r in {x | ∀ i, x.val i ≤ W},
      (∫⁻ Y : PieceTuple (G := G) D x.val,
        (∫⁻ _τ in physicalTwistBox x, ψ ⟨x,Y⟩ ∂volume) ∂pieceWP (G := G) D x.val) ∂positiveLengthMeasure) =
    ∫⁻ x : PositiveLengths r in {x | ∀ i, x.val i ≤ W},
      (∫⁻ Y : PieceTuple (G := G) D x.val, ψ ⟨x,Y⟩ ∂pieceWP (G := G) D x.val) *
        ∏ i, ENNReal.ofReal (x.val i) ∂positiveLengthMeasure := by
  apply lintegral_congr
  intro x
  exact lintegral_pieceWP_physicalTwists W₀ S D st ψ hψ x

end WP.V5.GenuineChildCut
