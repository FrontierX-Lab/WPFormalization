import Papers.WP.Proof.RandomGeometry.V5BCNative.WholePrefixCoupling.Actual

/-! OWN countable measurable family of the genuinely proved fixed-size
whole-child/full-Source prefix couplings. Choice is local to a theorem
proof, so no proof-dependent coupling DATA contaminates public TYPEs.
The zero-size branch is the ZERO measure, never an arbitrary probability. -/
noncomputable section
namespace WP.V5.Brownian.BC.ResidualChildPrefixKernel
open Common Common.Followup WholePrefixCoupling MeasureTheory ProbabilityTheory Set
open MeasurePrefixTV

/-- All actual initial types including0, every depth including0. A countable
size-indexed measurable family is proved from the individual couplings;
no parameter-measurable coupling theorem is assumed. -/
theorem exists_actual_whole_prefix_size_kernel (θ : SpineType)
    (S : ClassicalSpineSource θ) (h : ℕ) :
    ∃ K : Kernel ℕ (MarkedFiniteTree × Spine θ.val), K 0=0 ∧
      ∀ m : ℕ, 0 < m → IsProbabilityMeasure (K m) ∧
        (K m).map Prod.fst=fixedSizeMarkedTreeMeasure θ.val m ∧
        (K m).map Prod.snd=S.probability ∧
        (K m).real (wholeMismatch θ h)=prefixEventTV θ m h := by
  let F : ℕ → Measure (MarkedFiniteTree × Spine θ.val) := fun m =>
    if hm : 0 < m then (actual_whole_prefix_coupling_with_source θ S m h hm).choose else 0
  have hf (m : ℕ) (hm : 0 < m) : IsProbabilityMeasure (F m) ∧
      (F m).map Prod.fst=fixedSizeMarkedTreeMeasure θ.val m ∧
      (F m).map Prod.snd=S.probability ∧
      (F m).real (wholeMismatch θ h)=prefixEventTV θ m h := by
    dsimp only [F]
    rw [dite_eq_left hm]
    exact (actual_whole_prefix_coupling_with_source θ S m h hm).choose_spec
  let K : Kernel ℕ (MarkedFiniteTree × Spine θ.val) :=
    { toFun := F
      measurable' := measurable_of_countable _ }
  refine ⟨K,?_,hf⟩
  change F 0=0
  simp [F]

end WP.V5.Brownian.BC.ResidualChildPrefixKernel
