import Papers.WP.Proof.Geometry.ActualCuspCutoff.NeighborhoodDisk
import Papers.WP.Proof.Geometry.ActualCuspCutoff.OldSupportArea
import Papers.WP.Proof.Geometry.ActualCuspCutoff.MetricIncidencePacking
import Papers.WP.Proof.Geometry.ActualModifiedArea.PositiveArea

/-! The packed disks in N.3 are the actual filled old cusp tails at
the common smoothing depth. Their radius and mass are uniform. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Set MeasureTheory Metric
open scoped Classical UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledCapWeight WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.ActualFilledNormal
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance packedDiskDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance packedDiskFree : IsCancelSMul C.lift.group ℍ := C.free
local instance packedDiskMeasurable : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance packedDiskBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- The actual entire fixed-depth cusp disk, including its old horocycle
and the one added physical center. -/
def n1ClosedFilledCuspDisk (j : Fin C.atlas.count) : Set (FilledPoint C.lift.group) :=
  oldPoint C.lift.group '' closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j)) ∪
    {newPoint C.lift.group (sourceCuspEquiv C j)}

theorem measurable_n1ClosedFilledCuspDisk (j : Fin C.atlas.count) :
    MeasurableSet (n1ClosedFilledCuspDisk C j) := by
  have hCompact : IsCompact (n1ClosedFilledCuspDisk C j) := by
    unfold n1ClosedFilledCuspDisk
    rw [←sourceCuspEquiv_region C j,
      ←range_closedCenterDisk_at_depth C.lift.group _ normInnerCut normInnerCut_pos normInnerCut_lt_fillCut]
    exact isCompact_closedCenterDisk_range C.lift.group _ _
      (cuspDiskRadius_strictMono normInnerCut_pos normInnerCut_lt_fillCut)
  exact hCompact.isClosed.measurableSet

theorem n1ClosedFilledCuspDisk_disjoint :
    Pairwise (fun i j => Disjoint (n1ClosedFilledCuspDisk C i) (n1ClosedFilledCuspDisk C j)) := by
  intro i j hij
  have hne : sourceCuspEquiv C i ≠ sourceCuspEquiv C j := (sourceCuspEquiv C).injective.ne hij
  have hTail := cuspClassClosedTails_pairwiseDisjoint C.lift.group normInnerCut normInnerCut_pos
    (normInnerCut_le_outer.trans_lt (by norm_num)) hne
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  rcases hx with ⟨p,hp,rfl⟩|hcenter
  · rcases hy with ⟨q,hq,hqp⟩|hcenter'
    · have h : q = p := (show Function.Injective (oldPoint C.lift.group) from Sum.inl_injective) hqp
      subst q
      apply Set.disjoint_left.mp hTail
      · rw [sourceCuspEquiv_region]
        exact hp
      · rw [sourceCuspEquiv_region]
        exact hq
    · have h : (Sum.inl p : FilledPoint C.lift.group) = Sum.inr (sourceCuspEquiv C j) := hcenter'
      cases h
  · obtain rfl : x = newPoint C.lift.group (sourceCuspEquiv C i) := hcenter
    rcases hy with ⟨q,_,hcenter'⟩|hcenter'
    · change (Sum.inl q : FilledPoint C.lift.group) = Sum.inr (sourceCuspEquiv C i) at hcenter'
      cases hcenter'
    · exact hne (Sum.inr_injective hcenter')

/-- Each actual filled cusp disk contains at least the original positive
flat inner-disk area, in the same area measure used for the metric ball. -/
theorem n1_closed_filled_disk_mass_lower (j : Fin C.atlas.count) :
    ENNReal.ofReal capLowerMass ≤ areaMeasure (actualWeight C) (n1ClosedFilledCuspDisk C j) := by
  let ν := cuspMeasure C j normInnerCut
  let U := cuspRegion C.lift.group normInnerCut (C.atlas.generator j)
  let μ := OrbitSurface.area C.lift.group
  have hU : MeasurableSet U := (isOpen_cuspRegion C.lift.group normInnerCut (C.atlas.generator j)).measurableSet
  have hRestr : ν ≤ μ.restrict U := cuspMeasure_le_original C j normInnerCut normInnerCut_pos
    (normInnerCut_le_outer.trans (by norm_num))
  have hZero : ν Uᶜ = 0 := by
    have h := hRestr Uᶜ
    rw [Measure.restrict_apply hU.compl,compl_inter_self,measure_empty] at h
    exact le_antisymm h bot_le
  have hbal : ν U = ν univ := by
    have h := measure_add_measure_compl (μ:=ν) hU
    rwa [hZero,add_zero] at h
  have hDom : ν ≤ modifiedOldMeasure C := by
    have h := Finset.single_le_sum (f:=fun i => cuspMeasure C i normInnerCut)
      (fun _ _ => bot_le) (Finset.mem_univ j)
    exact h.trans ((le_add_of_nonneg_left bot_le).trans (original_cusp_measure_le_modified C))
  rw [actual_weight_area_eq_modified_measure,filledModifiedMeasure,
    Measure.map_apply (continuous_oldPoint C.lift.group).measurable (measurable_n1ClosedFilledCuspDisk C j)]
  refine (original_cusp_area_positive C j).trans ?_
  rw [←hbal]
  apply (measure_mono (μ:=ν) ?_).trans (hDom _)
  intro p hp
  exact Or.inl ⟨p,subset_closure hp,rfl⟩

/-- A single radius controls every actual filled closed disk for the
original modified metric. -/
theorem n1_closed_filled_disk_radius :
    ∃ D : ℝ, 0 < D ∧ ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      ∀ (root : FilledPoint C.lift.group), let X := sourcePointed C root; let _ : MetricSpace X := X.metric;
      ∀ j (p : X), p ∈ n1ClosedFilledCuspDisk C j →
        dist (α:=X) (newPoint C.lift.group (sourceCuspEquiv C j)) p ≤ D := by
  obtain ⟨D,hD,hR⟩ := actual_closed_cusp_filled_radius
  refine ⟨D,hD,?_⟩
  intro Γ n C root X hX j p hp
  let M := sourceGeometry C root
  let q := newPoint C.lift.group (sourceCuspEquiv C j)
  have hr : intrinsicEDist (actualWeight C) q p ≤ ENNReal.ofReal D := by
    rcases hp with ⟨x,hx,rfl⟩|hq
    · exact hR Γ n C j x hx
    · obtain rfl : p=q := hq
      rw [intrinsicEDist_self]
      exact bot_le
  exact (ENNReal.ofReal_le_ofReal_iff hD.le).mp (M.metric_eq q p ▸ hr)

/-- The two cusp multiplicities in N.3 follow from area packing of
the same genuine old-cusp disks in the modified metric. The remaining
ball-area input is the classical Bishop bound at one fixed radius. -/
theorem actual_n1_closed_cusp_packing :
    ∃ D : ℝ, 0 < D ∧ ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      ∀ (root : FilledPoint C.lift.group), let X := sourcePointed C root; let _ : MetricSpace X := X.metric;
      ∀ {I V : Type*} [Fintype I] (assign : Fin C.atlas.count → V)
      (vertex : V → X) (anchor : I → X) (face : I → Set X) (R M : ℝ), 0 ≤ M →
      (∀ x : X, areaMeasure (actualWeight C) (Metric.ball x (R+2*D+1)) ≤ ENNReal.ofReal M) →
      (∀ j, dist (α:=X) (newPoint C.lift.group (sourceCuspEquiv C j)) (vertex (assign j)) ≤ R) →
      (∀ i q, q ∈ face i → dist (α:=X) q (anchor i) ≤ R) →
      (∀ v, ((Finset.univ : Finset (Fin C.atlas.count)).filter (fun j => assign j=v)).card ≤
        ⌈M/capLowerMass⌉₊) ∧
        ∀ i, (oldSupportCusps C (face i)).card ≤ ⌈M/capLowerMass⌉₊ := by
  obtain ⟨D,hD,hR⟩ := n1_closed_filled_disk_radius
  refine ⟨D,hD,?_⟩
  intro Γ n C root X hX I V hI assign vertex anchor face R M hM hBall hA hF
  let center := fun j => newPoint C.lift.group (sourceCuspEquiv C j)
  let disk := n1ClosedFilledCuspDisk C
  have hc (j : Fin C.atlas.count) : center j ∈ disk j := Or.inr rfl
  have hd (j : Fin C.atlas.count) (x y : X) (hx : x ∈ disk j) (hy : y ∈ disk j) :
      dist x y ≤ 2*D := by
    have hx' := hR Γ n C root j x hx
    have hy' := hR Γ n C root j y hy
    change dist (center j) x ≤ D at hx'
    change dist (center j) y ≤ D at hy'
    rw [dist_comm] at hx'
    exact (dist_triangle x (center j) y).trans ((add_le_add hx' hy').trans_eq (by ring))
  have hPack := packed_filled_cusp_assignments (areaMeasure (actualWeight C)) assign vertex center anchor
    face disk R (2*D) capLowerMass M capLowerMass_positive hM hBall hA hF hc hd
    (measurable_n1ClosedFilledCuspDisk C) (n1ClosedFilledCuspDisk_disjoint C) (n1_closed_filled_disk_mass_lower C)
  refine ⟨hPack.1,fun i => (Finset.card_le_card ?_).trans (hPack.2 i)⟩
  intro j hj
  obtain ⟨p,hp,hpi⟩ := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,oldPoint C.lift.group p,hpi,Or.inl ⟨p,subset_closure hp,rfl⟩⟩

end WP.V5.Spectral.PlanarCutoffs
