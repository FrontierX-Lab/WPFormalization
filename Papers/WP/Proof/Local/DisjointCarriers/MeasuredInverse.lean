import Papers.WP.Proof.Local.GenuineCutFamily.ClassicalConsumer

/-! The physical child tuple realizes every positive WP test on the
common cut descriptor. The same actual descriptor isomorphism identifies
all children, including the two selected carriers. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.ReindexedCut
open WP.External WP.External.HyperbolicPacking WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicCusps

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (beta : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- Any invariant positive test of the actual product WP parameters has
an actual ambient readout. This uses the integrated law and applies to a
single common choice of the entire physical child family. -/
theorem positive_wp_cut_test_has_actual_parameter
    (K : ∀ p : ActualPoint A hcA beta D W,
      PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val)
    (hLaw : DisintegrationConclusions A hcA beta D W W₀ Slices st K)
    (Ψ : CutModuli (W0:=W₀) (D:=D) Slices st → ℝ≥0∞)
    (hΨ : Measurable Ψ) (hInv : InvariantObservable W₀ Slices D st Ψ)
    (hPos : 0 < ∫⁻x : PositiveLengths r in {x | ∀ e, x.val e ≤ W},
      (∫⁻Y : PieceTuple (G:=G) D x.val, Ψ ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val) *
        ∏e, ENNReal.ofReal (x.val e) ∂positiveLengthMeasure) :
    ∃p : ActualPoint A hcA beta D W, 0 < Ψ (decode A hcA beta D W W₀ Slices st K p) := by
  by_contra! hNo
  have hZero : trueShapeSum A hcA beta D W W₀ Slices st K Ψ = fun _=>0 := by
    funext X
    unfold trueShapeSum
    apply ENNReal.tsum_eq_zero.mpr
    intro s
    split_ifs with hDesc
    · exact le_antisymm (hNo ⟨X,s,hDesc⟩) bot_le
    · rfl
  have hEq := (hLaw Ψ hΨ hInv).2.2
  rw [hZero,lintegral_zero] at hEq
  have hCoeff : (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top D.orientationStabilizerIndex)
  exact mul_ne_zero hCoeff hPos.ne' hEq.symm

end WP.V5.ReindexedCut
