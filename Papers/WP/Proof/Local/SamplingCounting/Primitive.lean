import Papers.WP.Proof.Local.SamplingCounting.Kernel
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableLIntegral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace WP.V5.Local.SamplingCounting
open WP.V5.Local WP.V5.Local.Representation

/-- Literal number of m-th roots in the SAME actual group. -/
def rootCount (m : ℕ) (p : SurfaceGroup × PSL2) : ℝ≥0∞ :=
  subgroupCounting p.1.val {b | b^m=p.2}

theorem measurable_rootCount (m : ℕ) : Measurable (rootCount m) := by
  have ht : MeasurableSet {q : (SurfaceGroup × PSL2) × PSL2 | q.2 ^ m = q.1.2} :=
    (isClosed_eq (continuous_snd.pow m) (continuous_snd.comp continuous_fst)).measurableSet
  exact Kernel.measurable_kernel_prodMk_left
    (κ := subgroupCountingKernel.comap Prod.fst measurable_fst) ht

theorem rootCount_zero_iff (m : ℕ) (p : SurfaceGroup × PSL2) :
    rootCount m p = 0 ↔ ∀ b : PSL2, b ∈ p.1.val.group → b^m ≠ p.2 := by
  have hroot : MeasurableSet {b : PSL2 | b^m=p.2} :=
    (isClosed_eq (continuous_pow m) continuous_const).measurableSet
  rw [rootCount,subgroupCounting,Measure.restrict_apply hroot,Measure.count_eq_zero_iff]
  constructor
  · intro hempty b hb heq
    have h : b ∈ ({b : PSL2 | b^m=p.2} ∩ (p.1.val.group : Set PSL2)) := ⟨heq,hb⟩
    rw [hempty] at h
    exact h
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact h b hb.2 hb.1

theorem rootCount_one_zero_iff (p : SurfaceGroup × PSL2) :
    rootCount 1 p = 0 ↔ p.2 ∉ p.1.val.group := by
  rw [rootCount_zero_iff]
  simp only [pow_one]
  constructor
  · intro h ha
    exact h p.2 ha rfl
  · intro ha b hb heq
    exact ha (heq ▸ hb)

/-- The exact AMBIENT primitivity relation is jointly Borel on the actual
Chabauty discrete-group locus and PSL. All positive proper powers are tested;
both orientations and parabolics remain included. -/
theorem measurableSet_primitiveRelation :
    MeasurableSet {p : SurfaceGroup × PSL2 | IsPrimitiveIn p.1.val.group p.2} := by
  have hmem : MeasurableSet {p : SurfaceGroup × PSL2 | p.2 ∈ p.1.val.group} := by
    have h := ((measurableSet_singleton 0).preimage (measurable_rootCount 1)).compl
    convert h using 1
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_singleton_iff,
      rootCount_one_zero_iff, not_not]
  have hne : MeasurableSet {p : SurfaceGroup × PSL2 | p.2 ≠ 1} :=
    (measurableSet_eq_fun measurable_snd measurable_const).compl
  have hpower : MeasurableSet {p : SurfaceGroup × PSL2 | ∀ m : ℕ, 2 ≤ m → rootCount m p = 0} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro m
    apply MeasurableSet.iInter
    intro _hm
    exact (measurableSet_singleton 0).preimage (measurable_rootCount m)
  convert hmem.inter (hne.inter hpower) using 1
  ext p
  simp only [mem_ofPred_eq,mem_inter_iff,IsPrimitiveIn]
  constructor
  · rintro ⟨hm,hn,hpow⟩
    refine ⟨hm,hn,fun m hm => ?_⟩
    exact (rootCount_zero_iff m p).mpr (fun b hb => hpow b hb m hm)
  · rintro ⟨hm,hn,hpow⟩
    exact ⟨hm,hn,fun b hb m hm => (rootCount_zero_iff m p).mp (hpow m hm) b hb⟩

end WP.V5.Local.SamplingCounting
