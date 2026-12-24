import Papers.WP.Proof.Geometry.NativeQuotientGeometry.DirectMetric
import Papers.WP.Proof.Local.SamplingCounting.Kernel
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Measure.Prod

/-! Borel quotient distance and Dirichlet volume on the varying original PSL
quotient, using the actual subgroup counting kernel. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BallBorel

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.SamplingCounting
open WP.V5.Stage1.NativeQuotient

private theorem measurableSet_deck_exists {α : Type*} [MeasurableSpace α]
    {groupAt : α → SurfaceGroup} (hGroup : Measurable groupAt)
    {s : Set (α × PSL2)} (hs : MeasurableSet s) :
    MeasurableSet {x | ∃ a ∈ (groupAt x).val.group, (x,a) ∈ s} := by
  let κ := subgroupCountingKernel.comap groupAt hGroup
  have hCount := Kernel.measurable_kernel_prodMk_left (κ := κ) hs
  have hPos : MeasurableSet {x | κ x (Prod.mk x ⁻¹' s) ≠ 0} :=
    (measurableSet_eq_fun hCount measurable_const).compl
  convert hPos using 1
  ext x
  change (∃ a ∈ (groupAt x).val.group, (x,a) ∈ s) ↔ κ x (Prod.mk x ⁻¹' s) ≠ 0
  change _ ↔ subgroupCounting (groupAt x).val (Prod.mk x ⁻¹' s) ≠ 0
  rw [subgroupCounting, Measure.restrict_apply (measurable_prodMk_left hs),
    Measure.count_ne_zero_iff]
  constructor
  · rintro ⟨a,ha,hmem⟩
    exact ⟨a,hmem,ha⟩
  · rintro ⟨a,hmem,ha⟩
    exact ⟨a,ha,hmem⟩

/-- Away from the representative choice, every measurable family of actual
subgroups and upstairs points has measurable orbit distance. -/
theorem measurable_orbitDistance_of_measurable {α : Type*} [MeasurableSpace α]
    {groupAt : α → SurfaceGroup} {z w : α → ℍ}
    (hGroup : Measurable groupAt) (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun p => orbitDistance (groupAt p) (z p) (w p)) := by
  apply measurable_of_Iio
  intro r
  let s : Set (α × PSL2) := {q | dist (z q.1) (q.2 • w q.1) < r}
  have hAction : Measurable (fun q : α × PSL2 => q.2 • w q.1) :=
    (continuous_smul : Continuous (fun p : PSL2 × ℍ => p.1 • p.2)).measurable.comp
      (measurable_snd.prodMk (hw.comp measurable_fst))
  have hs : MeasurableSet s := measurableSet_lt ((hz.comp measurable_fst).dist hAction) measurable_const
  convert measurableSet_deck_exists hGroup hs using 1
  ext p
  change orbitDistance (groupAt p) (z p) (w p) < r ↔
    ∃ a ∈ (groupAt p).val.group, dist (z p) (a • w p) < r
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_orbitDistance_eq_dist (groupAt p) (z p) (w p)
    refine ⟨a,a.property,?_⟩
    change dist (z p) (a • w p) < r
    rwa [← ha]
  · rintro ⟨a,ha,h⟩
    have hMem : a • w p ∈ MulAction.orbit (Deck (groupAt p)) (w p) :=
      MulAction.mem_orbit_iff.mpr ⟨⟨a,ha⟩,rfl⟩
    exact (Metric.infDist_le_dist_of_mem hMem).trans_lt h

/-- Distance to the actual deck orbit is jointly Borel in the subgroup and
both upper-half-plane representatives. -/
theorem measurable_orbitDistance :
    Measurable (fun p : SurfaceGroup × ℍ × ℍ => orbitDistance p.1 p.2.1 p.2.2) :=
  measurable_orbitDistance_of_measurable measurable_fst measurable_snd.fst measurable_snd.snd

/-- Joint Borel membership in the original, lexicographically tie-broken
Dirichlet domains. -/
theorem measurableSet_dirichletDomain_joint :
    MeasurableSet {p : SurfaceGroup × ℍ | p.2 ∈ dirichletDomain p.1} := by
  let s : Set ((SurfaceGroup × ℍ) × PSL2) := {q |
    ¬ (dist UpperHalfPlane.I q.1.2 < dist UpperHalfPlane.I (q.2 • q.1.2) ∨
      dist UpperHalfPlane.I q.1.2 = dist UpperHalfPlane.I (q.2 • q.1.2) ∧
      coordinateLE q.1.2 (q.2 • q.1.2))}
  have hz : Measurable (fun q : (SurfaceGroup × ℍ) × PSL2 => q.1.2) := measurable_fst.snd
  have ha : Measurable (fun q : (SurfaceGroup × ℍ) × PSL2 => q.2 • q.1.2) :=
    (continuous_smul : Continuous (fun p : PSL2 × ℍ => p.1 • p.2)).measurable.comp
      (measurable_snd.prodMk hz)
  have hd := (measurable_const (a := UpperHalfPlane.I)).dist hz
  have hd' := (measurable_const (a := UpperHalfPlane.I)).dist ha
  have hre := UpperHalfPlane.continuous_re.measurable.comp hz
  have hre' := UpperHalfPlane.continuous_re.measurable.comp ha
  have him := UpperHalfPlane.continuous_im.measurable.comp hz
  have him' := UpperHalfPlane.continuous_im.measurable.comp ha
  have hCoord : MeasurableSet {q : (SurfaceGroup × ℍ) × PSL2 |
      coordinateLE q.1.2 (q.2 • q.1.2)} :=
    (measurableSet_lt hre hre').union
      ((measurableSet_eq_fun hre hre').inter (measurableSet_le him him'))
  have hs : MeasurableSet s :=
    ((measurableSet_lt hd hd').union ((measurableSet_eq_fun hd hd').inter hCoord)).compl
  convert (measurableSet_deck_exists (groupAt := Prod.fst) measurable_fst hs).compl using 1
  ext p
  change p.2 ∈ dirichletDomain p.1 ↔ ¬ ∃ a ∈ p.1.val.group, (p,a) ∈ s
  constructor
  · intro hp
    rintro ⟨a,ha,hbad⟩
    exact hbad (hp ⟨a,ha⟩)
  · intro hp a
    by_contra hbad
    exact hp ⟨a,a.property,hbad⟩

/-- The restricted hyperbolic area upstairs is a measurable family on the
same domains that define the physical area of the original quotients. -/
theorem measurable_dirichletVolume :
    Measurable (fun Γ : SurfaceGroup => (volume : Measure ℍ).restrict (dirichletDomain Γ)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hSet : MeasurableSet {p : SurfaceGroup × ℍ | p.2 ∈ s ∧ p.2 ∈ dirichletDomain p.1} :=
    (measurable_snd hs).inter measurableSet_dirichletDomain_joint
  simp_rw [Measure.restrict_apply hs]
  convert measurable_measure_prodMk_left (ν := volume) hSet using 1
  funext Γ
  congr 1

private theorem orbitDistance_eq_of_dirichlet (Γ : SurfaceGroup) {z : ℍ}
    (hz : z ∈ dirichletDomain Γ) : orbitDistance Γ UpperHalfPlane.I z = dist UpperHalfPlane.I z := by
  obtain ⟨a,ha⟩ := exists_orbitDistance_eq_dist Γ UpperHalfPlane.I z
  apply le_antisymm
  · exact Metric.infDist_le_dist_of_mem (MulAction.mem_orbit_self z)
  · rw [ha]
    rcases hz a with h | ⟨h,_⟩
    · exact h.le
    · exact h.le

theorem preimage_ambientClosedBall_inter_dirichletDomain (Γ : SurfaceGroup) (r : ℝ) :
    projection Γ ⁻¹' ambientClosedBall Γ r ∩ dirichletDomain Γ =
      Metric.closedBall UpperHalfPlane.I r ∩ dirichletDomain Γ := by
  ext z
  constructor
  · rintro ⟨hz,hDom⟩
    refine ⟨?_,hDom⟩
    change orbitDistance Γ UpperHalfPlane.I z ≤ r at hz
    rwa [orbitDistance_eq_of_dirichlet Γ hDom, dist_comm] at hz
  · rintro ⟨hz,hDom⟩
    refine ⟨?_,hDom⟩
    change orbitDistance Γ UpperHalfPlane.I z ≤ r
    rw [orbitDistance_eq_of_dirichlet Γ hDom, dist_comm]
    exact hz

theorem measurableSet_native_ambientClosedBall (Γ : SurfaceGroup) (r : ℝ) :
    MeasurableSet (ambientClosedBall Γ r) := by
  let : T2Space (OrbitSurface Γ) := nativeOrbit_t2 Γ
  rw [native_ambientClosedBall_eq_image]
  exact ((isCompact_closedBall UpperHalfPlane.I r).image (continuous_projection Γ)).isClosed.measurableSet

/-- The original quotient ball's finite area equals the area of the closed
upstairs ball restricted to the same Dirichlet transversal. -/
theorem native_ambientClosedBall_area (Γ : SurfaceGroup) (r : ℝ) :
    area Γ (ambientClosedBall Γ r) =
      ((volume : Measure ℍ).restrict (dirichletDomain Γ)) (Metric.closedBall UpperHalfPlane.I r) := by
  have hBall := measurableSet_native_ambientClosedBall Γ r
  rw [area, Measure.map_apply (measurable_projection Γ) hBall,
    Measure.restrict_apply (measurable_projection Γ hBall),
    Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
  rw [preimage_ambientClosedBall_inter_dirichletDomain]

/-- Physical area of the original ambient quotient ball is Borel in the
actual rooted surface group. -/
theorem measurable_native_ambientClosedBall_area (r : ℝ) :
    Measurable (fun Γ : SurfaceGroup => area Γ (ambientClosedBall Γ r)) := by
  simp_rw [native_ambientClosedBall_area]
  exact (Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp
    measurable_dirichletVolume

end WP.V5.Local.BallBorel
