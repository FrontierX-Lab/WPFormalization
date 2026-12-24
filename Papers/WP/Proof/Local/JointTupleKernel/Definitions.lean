import Papers.WP.Proof.Local.FixedTuple.Quotient

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Classical ENNReal
namespace WP.V5.Stage1.JointTupleKernel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.FixedTuple

/-- The literal two-frame ordered primitive-tuple sum in ONE actual group.
Both windows are retained; a joint test need not be a class function. -/
def rawJointTupleSum (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞) (h k : PSL2) : ℝ≥0∞:=
  tupleSum Gamma R j univ (fun a=>tupleSum Gamma R j univ (F a) k) h

theorem rawJointTupleSum_deck_left (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞) (g : Deck Gamma) (h k : PSL2) :
    rawJointTupleSum Gamma R j F ((g : PSL2)*h) k=rawJointTupleSum Gamma R j F h k:=by
  apply tupleSum_deck_mul Gamma R j univ (by intro a b; simp)

theorem rawJointTupleSum_deck_right (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞) (g : Deck Gamma) (h k : PSL2) :
    rawJointTupleSum Gamma R j F h ((g : PSL2)*k)=rawJointTupleSum Gamma R j F h k:=by
  unfold rawJointTupleSum
  congr 1
  funext a
  exact tupleSum_deck_mul Gamma R j univ (by intro a b; simp) (F a) g k

/-- Descended on BOTH actual frame quotients, with independent deck
invariance proved from literal primitive-tuple reindexing. -/
def quotientJointTupleSum (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞) : FrameBundle Gamma×FrameBundle Gamma→ℝ≥0∞:=
  fun p=>Quotient.liftOn₂' p.1 p.2 (rawJointTupleSum Gamma R j F) (by
    intro h k h' k' hh hk
    obtain ⟨a,rfl⟩:=MulAction.mem_orbit_iff.mp hh
    obtain ⟨b,rfl⟩:=MulAction.mem_orbit_iff.mp hk
    change rawJointTupleSum Gamma R j F ((a : PSL2)*h') ((b : PSL2)*k')=_
    rw [rawJointTupleSum_deck_left,rawJointTupleSum_deck_right])

@[simp] theorem quotientJointTupleSum_projection (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞) (h k : PSL2) :
    quotientJointTupleSum Gamma R j F (frameProjection Gamma h,frameProjection Gamma k)=
      rawJointTupleSum Gamma R j F h k:=rfl

end WP.V5.Stage1.JointTupleKernel
