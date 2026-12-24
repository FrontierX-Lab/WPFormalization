import Papers.WP.Proof.Local.SamplingFamily.RawFrame

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane ENNReal
namespace WP.V5.Local.SamplingFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.SamplingCounting

/-- The EXACT lexicographically tie-broken Dirichlet predicate. -/
def dirichletGood (z : ℍ) (a : PSL2) : Prop :=
  dist UpperHalfPlane.I z < dist UpperHalfPlane.I (a • z) ∨
    dist UpperHalfPlane.I z = dist UpperHalfPlane.I (a • z) ∧ coordinateLE z (a • z)

theorem measurableSet_dirichletGood :
    MeasurableSet {p : ℍ × PSL2 | dirichletGood p.1 p.2} := by
  have hact : Continuous (fun p : ℍ × PSL2 => p.2 • p.1) := continuous_snd.smul continuous_fst
  have hz : Continuous (fun p : ℍ × PSL2 => dist UpperHalfPlane.I p.1) :=
    continuous_const.dist continuous_fst
  have ha : Continuous (fun p : ℍ × PSL2 => dist UpperHalfPlane.I (p.2 • p.1)) :=
    continuous_const.dist hact
  unfold dirichletGood coordinateLE
  exact ((isOpen_lt hz ha).measurableSet).union
    (((isClosed_eq hz ha).measurableSet).inter
      (((isOpen_lt (UpperHalfPlane.continuous_re.comp continuous_fst)
        (UpperHalfPlane.continuous_re.comp hact)).measurableSet).union
        (((isClosed_eq (UpperHalfPlane.continuous_re.comp continuous_fst)
          (UpperHalfPlane.continuous_re.comp hact)).measurableSet).inter
          ((isClosed_le (UpperHalfPlane.continuous_im.comp continuous_fst)
            (UpperHalfPlane.continuous_im.comp hact)).measurableSet))))

/-- Literal number of deck elements violating the fixed Dirichlet rule. -/
def badDirichletCount (p : SurfaceGroup × ℍ) : ℝ≥0∞ :=
  subgroupCounting p.1.val {a | ¬ dirichletGood p.2 a}

theorem measurable_badDirichletCount : Measurable badDirichletCount := by
  have ht : MeasurableSet {q : (SurfaceGroup × ℍ) × PSL2 | ¬ dirichletGood q.1.2 q.2} :=
    (measurableSet_dirichletGood.preimage (measurable_fst.snd.prodMk measurable_snd)).compl
  exact Kernel.measurable_kernel_prodMk_left
    (κ := subgroupCountingKernel.comap Prod.fst measurable_fst) ht

theorem badDirichletCount_zero_iff (Gamma : SurfaceGroup) (z : ℍ) :
    badDirichletCount (Gamma,z) = 0 ↔ z ∈ dirichletDomain Gamma := by
  have ht : MeasurableSet {a : PSL2 | ¬ dirichletGood z a} :=
    (measurableSet_dirichletGood.preimage (measurable_const.prodMk measurable_id)).compl
  rw [badDirichletCount,subgroupCounting,Measure.restrict_apply ht,Measure.count_eq_zero_iff]
  constructor
  · intro he a
    by_contra ha
    have hh : (a : PSL2) ∈ ({a : PSL2 | ¬ dirichletGood z a} ∩ (Gamma.val.group : Set PSL2)) :=
      ⟨ha,a.property⟩
    rw [he] at hh
    exact hh
  · intro hz
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact ha.1 (hz ⟨a,ha.2⟩)

/-- Joint Borel actual Dirichlet domain, including the original coordinate
tie rule. No family fundamental-domain or area identity is an input field. -/
theorem measurableSet_dirichletRelation :
    MeasurableSet {p : SurfaceGroup × ℍ | p.2 ∈ dirichletDomain p.1} := by
  have h := (measurableSet_singleton (0 : ℝ≥0∞)).preimage measurable_badDirichletCount
  convert h using 1
  ext p
  exact (badDirichletCount_zero_iff p.1 p.2).symm

theorem measurable_areaMass : Measurable (fun Gamma : SurfaceGroup => area Gamma univ) := by
  have hm : Measurable (fun Gamma : SurfaceGroup => (volume : Measure ℍ) (dirichletDomain Gamma)) :=
    Kernel.measurable_kernel_prodMk_left (κ := Kernel.const SurfaceGroup (volume : Measure ℍ))
      measurableSet_dirichletRelation
  simpa only [area_univ] using hm

end WP.V5.Local.SamplingFamily
