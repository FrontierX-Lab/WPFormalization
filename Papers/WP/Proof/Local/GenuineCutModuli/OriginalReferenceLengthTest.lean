import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceCoverLengths

/-! Measurable nonnegative tests of the actual ordered reference lengths. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 240000

open Set Function MeasureTheory
open scoped MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {g n r : ℕ} {hg : Stable g n} (S : ClassicalWPTypeSource SB g n hg)

local notation "C[" b "]" => @ReferenceOrderedCutCover Ψ G H A hc SB g n r hg S b
local notation "ℓ[" b "]" => @originalReferenceOrderedCutLengths Ψ G H A hc SB g n r hg S b

/-- A nonnegative test restricted to the original ordered cutoff. -/
def originalReferenceOrderedCutLengthTest (b : Fin r → Deck S.reference.val)
    (W : ℝ) (F : (Fin r → ℝ) → ℝ≥0∞) : C[b] → ℝ≥0∞ :=
  {z : C[b] | ∀ i, (ℓ[b]) z i ≤ W}.indicator (F ∘ (ℓ[b]))

/-- The actual ordered cover length and cutoff are Borel. -/
theorem measurable_originalReferenceOrderedCutLengthTest (b : Fin r → Deck S.reference.val)
    (W : ℝ) (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (originalReferenceOrderedCutLengthTest S b W F) := by
  have hLen := measurable_originalReferenceOrderedCutLengths S b
  refine (hF.comp hLen).indicator ?_
  rw [show {z : C[b] | ∀ i, (ℓ[b]) z i ≤ W} = ⋂ i : Fin r, {z | (ℓ[b]) z i ≤ W} by ext z; simp]
  exact MeasurableSet.iInter fun i => measurableSet_le ((measurable_pi_apply i).comp hLen) measurable_const

end WP.V5.GenuineChildCut
