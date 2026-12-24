import Papers.WP.Proof.Local.GenuineCutModuli.PieceWPKernel
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Physical edge periods integrated over the original joint cut face. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

/-- The fibre of the original physical twist inequalities over the given
ordered positive edge lengths. -/
def physicalTwistBox {r : ℕ} (x : PositiveLengths r) : Set (Fin r → ℝ) :=
  univ.pi fun e => Ico 0 (x.val e)

@[simp] theorem mem_physicalTwistBox {r : ℕ} (x : PositiveLengths r) (τ : Fin r → ℝ) :
    τ ∈ physicalTwistBox x ↔ ∀ e, 0 ≤ τ e ∧ τ e < x.val e := by
  simp [physicalTwistBox, Set.mem_pi]

/-- The original joint physical interval condition is Borel in the independent
edge lengths and the actual twist parameters. -/
theorem measurableSet_physicalTwists {r : ℕ} :
    MeasurableSet {p : PositiveLengths r × (Fin r → ℝ) | p.2 ∈ physicalTwistBox p.1} := by
  have he : {p : PositiveLengths r × (Fin r → ℝ) | p.2 ∈ physicalTwistBox p.1} =
      ⋂ e : Fin r, {p | 0 ≤ p.2 e} ∩ {p | p.2 e < p.1.val e} := by
    ext p
    simp
  rw [he]
  exact MeasurableSet.iInter fun e =>
    (measurableSet_le measurable_const ((measurable_pi_apply e).comp measurable_snd)).inter
      (measurableSet_lt ((measurable_pi_apply e).comp measurable_snd)
        ((measurable_pi_apply e).comp (measurable_subtype_coe.comp measurable_fst)))

/-- Each independent physical edge contributes its full period, including an
edge incident twice at one component. -/
theorem volume_physicalTwistBox {r : ℕ} (x : PositiveLengths r) :
    (volume : Measure (Fin r → ℝ)) (physicalTwistBox x) = ∏ e, ENNReal.ofReal (x.val e) := by
  rw [physicalTwistBox, Real.volume_pi_Ico]
  simp

universe u v w

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    (W₀ : ClassicalWPSource B) (S : ClassicalBorderedSlices W₀)
    {n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- Integrating out the literal physical twist box in the original piece WP
fibre gives exactly the density in the genuine cut conclusion. -/
theorem lintegral_pieceWP_physicalTwists
    (ψ : CutModuli (W0 := W₀) (D := D) S st → ℝ≥0∞) (hψ : Measurable ψ)
    (x : PositiveLengths r) :
    (∫⁻ Y : PieceTuple (G := G) D x.val, (∫⁻ _τ in physicalTwistBox x, ψ ⟨x, Y⟩ ∂volume)
      ∂pieceWP (G := G) D x.val) =
    (∫⁻ Y : PieceTuple (G := G) D x.val, ψ ⟨x, Y⟩ ∂pieceWP (G := G) D x.val) *
      ∏ e, ENNReal.ofReal (x.val e) := by
  have hY : Measurable (fun Y : PieceTuple (G := G) D x.val => ψ ⟨x, Y⟩) := by
    apply hψ.comp
    apply measurable_comap_iff.mpr
    change Measurable (fun Y : PieceTuple (G := G) D x.val => (x.val,
      fun c => moduliSlice (pieceReference W₀ D st c) (cutLengthFace D x c)
        (((S.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm (Y c))))
    refine measurable_const.prodMk (measurable_pi_iff.mpr fun c => ?_)
    exact (measurable_moduliSlice (pieceReference W₀ D st c) (cutLengthFace D x c)).comp
      (((S.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm.measurable.comp
        (measurable_pi_apply c))
  simp_rw [setLIntegral_const, volume_physicalTwistBox, mul_comm (a := _) (b := ∏ e, ENNReal.ofReal (x.val e))]
  rw [lintegral_const_mul _ hY]

end WP.V5.GenuineChildCut
