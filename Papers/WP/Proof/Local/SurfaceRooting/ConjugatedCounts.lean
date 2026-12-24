import Papers.WP.Proof.Local.SamplingFamily.RawFrame

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace WP.V5.Local.SurfaceRooting
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.SamplingCounting WP.V5.Local.SamplingFamily

/-- Literal count of ORIGINAL Γ elements whose actual frame read lies in s. -/
def conjugatedCount (p : SurfaceGroup × PSL2) (s : Set PSL2) : ℝ≥0∞ :=
  subgroupCounting p.1.val {a : PSL2 | readAt p.2 a ∈ s}

theorem measurable_conjugatedCount (s : Set PSL2) (hs : MeasurableSet s) :
    Measurable (fun p : SurfaceGroup × PSL2 => conjugatedCount p s) := by
  have hr : Measurable (fun p : (SurfaceGroup × PSL2) × PSL2 => readAt p.1.2 p.2) := by
    unfold readAt
    fun_prop
  exact Kernel.measurable_kernel_prodMk_left
    (κ := subgroupCountingKernel.comap Prod.fst measurable_fst) (hs.preimage hr)

/-- Exact emptiness test for the true conjugated subgroup. No enumeration,
arbitrary subgroup map or simple-counting replacement appears. -/
theorem conjugatedCount_zero_iff (p : SurfaceGroup × PSL2) (s : Set PSL2) (hs : MeasurableSet s) :
    conjugatedCount p s=0 ↔ Disjoint ((reframedSurface p.1 p.2).val.group : Set PSL2) s := by
  have ht : MeasurableSet {a : PSL2 | readAt p.2 a ∈ s} := by
    apply hs.preimage
    unfold readAt
    fun_prop
  rw [conjugatedCount,subgroupCounting,Measure.restrict_apply ht,Measure.count_eq_zero_iff]
  rw [Set.disjoint_left]
  constructor
  · intro he b hb hbs
    have hc : p.2*b*p.2⁻¹ ∈ ({a : PSL2 | readAt p.2 a ∈ s} ∩ (p.1.val.group : Set PSL2)) := by
      refine ⟨?_,hb⟩
      change readAt p.2 (p.2*b*p.2⁻¹) ∈ s
      have he : readAt p.2 (p.2*b*p.2⁻¹)=b := by unfold readAt; group
      rwa [he]
    rw [he] at hc
    exact hc
  · intro hd
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro a ⟨ha,haG⟩
    apply hd ?_ ha
    change p.2*(p.2⁻¹*a*p.2)*p.2⁻¹ ∈ p.1.val.group
    have he : p.2*(p.2⁻¹*a*p.2)*p.2⁻¹=a := by group
    rw [he]
    exact haG

end WP.V5.Local.SurfaceRooting
