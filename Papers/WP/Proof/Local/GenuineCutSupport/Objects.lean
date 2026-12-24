import Papers.WP.Proof.Local.GenuineCutFamily.ClassicalConsumer
import Papers.WP.Proof.Local.ActualSupportFunctor.RegularityBorel

/-! Actual tuple-fibre observables on the genuine cut-moduli space. Root
selection is a finite sum over all legitimate roots, never an arbitrary Fin
selector assumed invariant under the full unrooted stabilizer. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped ENNReal BigOperators Classical
namespace WP.V5.CutSupport
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.ActualCutFibres WP.V5.ActualSupportFunctor

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  {n r : ℕ} (D : MulticurveCutData n r)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- The existing actual NN full-support tuple fibre on the SAME source
moduli point and the existing joint holonomy sigma algebra. -/
def componentFibre (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞)
    (hf : Measurable f) (c : Fin D.components)
    (t : CutModuli (W0:=W0) (D:=D) S st) : ℝ≥0∞ :=
  totalActualFibre (pieceReference W0 D st c) R j f hf (zeroSlots D c)
    ((cutModuliToTotal W0 S D st t).2 c)

/-- The same component fibre read at its actual quotient point. -/
def componentFibreOnRepresentative (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞)
    (c : Fin D.components) (t : CutModuli (W0 := W0) (D := D) S st) : ℝ≥0∞ :=
  totalActualFibreOnRepresentative (pieceReference W0 D st c) R j f (zeroSlots D c)
    ((cutModuliToTotal W0 S D st t).2 c)

theorem componentFibreOnRepresentative_eq (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞)
    (hf : Measurable f) (c : Fin D.components) (t : CutModuli (W0 := W0) (D := D) S st) :
    componentFibreOnRepresentative W0 S D st R j f c t = componentFibre W0 S D st R j f hf c t :=
  totalActualFibreOnRepresentative_eq (pieceReference W0 D st c) R j f hf (zeroSlots D c)
    ((cutModuliToTotal W0 S D st t).2 c)

/-- Stable-root complexity written without truncated subtraction. The
second clause is exactly 2h+a+k <= M+2, with ALL cusp and physical slots.
Both sides of a loop contribute to the true boundary count. -/
def legitimateRoot (M : ℕ) (c : Fin D.components) : Prop :=
  (∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c) ∧
    2*D.genus c+D.boundaryCount c ≤ M+2

/-- All legitimate roots are summed. No choice of root is built into the
observable, and no root-fixation hypothesis or ordinary law is introduced. -/
def carrierObservable (M : ℕ) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (t : CutModuli (W0:=W0) (D:=D) S st) : ℝ≥0∞ :=
  ∑ c : Fin D.components,
    if legitimateRoot D M c then componentFibre W0 S D st R j f hf c t else 0

end WP.V5.CutSupport
