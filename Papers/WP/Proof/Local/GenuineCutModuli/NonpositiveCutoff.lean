import Papers.WP.Proof.Local.GenuineCutModuli.DisintegrationTarget
import Papers.WP.Proof.Local.GenuineCutModuli.PieceWPKernel

/-! The physical cutoff excludes every nonempty ordered cut when it is
nonpositive. This gives the exact source conclusion also at the endpoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

universe u v w

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
    (hc : CompleteAmbient A) {B : SourceBundle A hc}
    (W₀ : ClassicalWPSource B) (S : ClassicalBorderedSlices W₀) {g n r : ℕ}
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (CoherentLift.chosenSourceLift (A.model g n X).surface).group)
    (D : MulticurveCutData n r) (W : ℝ)
    (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- The genuine child-cut theorem for the full nonpositive cutoff range on a
nonempty ordered set of physical edges. -/
theorem classicalGenuineChildDisintegration_nonpositive_cutoff (hg : WP.Stable g n)
    (hr : 0 < r) (hW : W ≤ 0) :
    ClassicalGenuineChildDisintegrationTarget A hc β D W W₀ S st hg := by
  intro _ _ _ _ _ F _ Ψ hΨ _
  let i : Fin r := ⟨0, hr⟩
  have hShape (X : G.Moduli g n (fun _ => 0)) :
      trueShapeSum A hc β D W W₀ S st F Ψ X = 0 := by
    let : IsEmpty (Window (A.model g n X) r W) := ⟨fun σ =>
      (not_lt_of_ge ((σ.property.2.2.2 i).trans hW))
        (((A.model g n X).curves.representative (σ.val i)).period_pos)⟩
    unfold trueShapeSum
    exact tsum_empty
  have hFace : {x : PositiveLengths r | ∀ e, x.val e ≤ W} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (not_lt_of_ge ((hx i).trans hW)) (x.property i)
  refine ⟨?_, measurable_pieceWP_lintegral W₀ S D st Ψ hΨ, ?_⟩
  · rw [show trueShapeSum A hc β D W W₀ S st F Ψ = fun _ => 0 from funext hShape]
    exact measurable_const
  · simp only [hShape, hFace, lintegral_zero, setLIntegral_empty, mul_zero]

end WP.V5.GenuineChildCut
