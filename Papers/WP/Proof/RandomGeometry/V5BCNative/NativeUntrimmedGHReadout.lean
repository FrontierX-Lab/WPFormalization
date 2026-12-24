import Papers.WP.Proof.RandomGeometry.V5BCNative.UntrimmedGHReadout
import Papers.WP.Proof.Geometry.MeasuredScaling.NativeQuotientScaling

/-! The untrimmed GH readout of the native surface uses exactly the same
carrier and metric as the coherent SL quotient. -/
noncomputable section
open Set Metric MeasureTheory GromovHausdorff
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicCusps WP.V5.MeasuredGeometry

namespace WP.V5.Brownian

/-- The native original unit ball, with the root and measure then forgotten. -/
def nativeUntrimmedUnitBallGH (Γ : SurfaceGroup) (o : OrbitSurface Γ) (L : ℝ)
    (hL : 0 < L) : GHSpace :=
  compactGHPToGH (compactBallGHP (scaledNativeQuotient L⁻¹ (inv_pos.mpr hL) 1 Γ o) 1)

theorem actual_untrimmed_gh_eq_native (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (o : OrbitSurface Γ) (L : ℝ) (hL : 0 < L) :
    let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
    actualUntrimmedUnitBallGH l.group ((liftEquiv Γ l).symm o) L hL =
      nativeUntrimmedUnitBallGH Γ o L hL := by
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let e := liftEquiv Γ l
  let a := L⁻¹
  let ha := inv_pos.mpr hL
  let X₀ : ProperPointedMeasured :=
    { Carrier := SLQuotient Γ l
      metric := inferInstance
      measurable := inferInstance
      borel := inferInstance
      proper := inferInstance
      locallyFinite := inferInstance
      root := e.symm o
      measure := 0 }
  let X := scaleProper a ha 1 X₀
  let Y := scaledNativeQuotient a ha 1 Γ o
  let F : X ≃ Y := e
  have hraw : actualUntrimmedUnitBallGH l.group (e.symm o) L hL =
      toGHSpace (X.closedBall 1) :=
    (compactGHPToGH_actual_untrimmed l.group (e.symm o) 0 L hL).symm
  change actualUntrimmedUnitBallGH l.group (e.symm o) L hL = toGHSpace (Y.closedBall 1)
  rw [hraw]
  have hd (x y : X) : dist x y = dist (F x) (F y) :=
    (scaleProper_dist a ha 1 X₀ x y).trans
      ((congrArg (a * ·) (lift_distance Γ l x y)).trans
        (scaledNativeQuotient_dist a ha 1 Γ o (e x) (e y)).symm)
  have hroot : F X.root = Y.root := e.apply_symm_apply o
  have hB (x : X) : x ∈ closedBall X.root 1 ↔ F x ∈ closedBall Y.root 1 := by
    rw [mem_closedBall, mem_closedBall, hd, hroot]
  let f : X.closedBall 1 ≃ Y.closedBall 1 := F.subtypeEquiv hB
  refine toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨⟨f, Isometry.of_dist_eq ?_⟩⟩
  intro x y
  exact (hd x.val y.val).symm

/-- Native original compact balls of every actual infinite-cusp surface
leave every compact GH family. The coherent lift identifies the very same
metric on the entire untrimmed ball. -/
theorem original_native_untrimmed_gh_escape_compact (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [Infinite (ParabolicCuspClass l.group)] (o : OrbitSurface Γ) (C : Set GHSpace) (hC : IsCompact C) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ hL : 0 < L,
      nativeUntrimmedUnitBallGH Γ o L hL ∉ C := by
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨L₀, hL₀, h⟩ := original_untrimmed_unit_balls_escape_compact
    l.group ((liftEquiv Γ l).symm o) C hC
  refine ⟨L₀, hL₀, ?_⟩
  intro L hL hP
  rw [← actual_untrimmed_gh_eq_native Γ l o L hP]
  exact h L hL hP

end WP.V5.Brownian
