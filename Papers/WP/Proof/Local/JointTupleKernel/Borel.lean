import Papers.WP.Proof.Local.JointTupleKernel.Definitions

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Function
open scoped Classical ENNReal
namespace WP.V5.Stage1.JointTupleKernel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.FixedTuple

/-- Joint Borel measurability is derived for the actual double raw-frame
sum, rather than assuming separate measurability implies joint measurability. -/
theorem measurable_rawJointTupleSum (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : PSL2×PSL2=>rawJointTupleSum Gamma R j F p.1 p.2):=by
  unfold rawJointTupleSum tupleSum
  apply Measurable.tsum
  intro a
  simp only [mem_univ,ite_true]
  have ha : MeasurableSet {p : PSL2×PSL2|p.1∈windowFrames Gamma R j a}:=
    (measurableSet_windowFrames Gamma R j a).preimage measurable_fst
  have hh : Measurable (fun p : PSL2×PSL2=>∑'b : PrimitiveDeckTuple Gamma j,
      (windowFrames Gamma R j b).indicator
        (fun k=>F (readTuple Gamma j p.1 a) (readTuple Gamma j k b)) p.2):=by
    apply Measurable.tsum
    intro b
    have hb : MeasurableSet {p : PSL2×PSL2|p.2∈windowFrames Gamma R j b}:=
      (measurableSet_windowFrames Gamma R j b).preimage measurable_snd
    exact (hF.comp (((continuous_readTuple Gamma j a).comp continuous_fst).prodMk
      ((continuous_readTuple Gamma j b).comp continuous_snd)).measurable).indicator hb
  exact hh.indicator ha

/-- BOTH quotient projections are used simultaneously. This is a genuine
Borel function on the product of the actual oriented frame quotients. -/
theorem measurable_quotientJointTupleSum (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    Measurable (quotientJointTupleSum Gamma R j F):=by
  let :=frameBundle_t2 Gamma
  let :=frameBundle_secondCountable Gamma
  let p : PSL2×PSL2→FrameBundle Gamma×FrameBundle Gamma:=
    fun z=>(frameProjection Gamma z.1,frameProjection Gamma z.2)
  have hp : Continuous p:=(continuous_frameProjection Gamma).comp continuous_fst |>.prodMk
    ((continuous_frameProjection Gamma).comp continuous_snd)
  have hs : Surjective p:=by
    rintro ⟨x,y⟩
    obtain ⟨h,rfl⟩:=Quotient.mk_surjective x
    obtain ⟨k,rfl⟩:=Quotient.mk_surjective y
    exact ⟨(h,k),rfl⟩
  apply (Measurable.measurable_comp_iff_of_surjective hp.measurable hs).mp
  exact measurable_rawJointTupleSum Gamma R j F hF

end WP.V5.Stage1.JointTupleKernel
