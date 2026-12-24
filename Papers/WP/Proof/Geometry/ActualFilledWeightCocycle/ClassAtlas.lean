import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.ClassCrossWeight
import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.Atlas
import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.FiniteAgreement
import Papers.WP.Proof.Geometry.ActualFilledWeightArea.Whole

/-! Construct the original positive smooth conformal weight over the
whole filled quotient with no total area or compactness premise. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter IsManifold
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff

namespace WP.V5.Spectral.FilledWeightCocycle
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.FilledCapWeight
open WP.V5.Geometry.ConformalNormal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem group_center_old_weight_cocycle (c : ParabolicCuspClass Γ) (p : OrbitSurface Γ) (z : ℂ)
    (hz : z ∈ ((centerFilledChart Γ c).symm.trans (oldFilledChart Γ p)).source) :
    centerWeight z = groupOldWeight Γ (oldFilledChart Γ p ((centerFilledChart Γ c).symm z)) *
      ‖deriv ((centerFilledChart Γ c).symm.trans (oldFilledChart Γ p)) z‖^2 := by
  let f := oldFilledChart Γ p
  let g := centerFilledChart Γ c
  change z ∈ g.target ∧ g.symm z ∈ f.source at hz
  let x := f (g.symm z)
  have hx : x ∈ (f.symm.trans g).source := by
    change f (g.symm z) ∈ f.target ∧ f.symm (f (g.symm z)) ∈ g.source
    exact ⟨f.map_source hz.2,by rw [f.left_inv hz.2]; exact g.map_target hz.1⟩
  have hv : g (f.symm x) = z := by
    change g (f.symm (f (g.symm z))) = z
    rw [f.left_inv hz.2,g.right_inv hz.1]
  have hf := group_old_center_weight_cocycle Γ p c x hx
  change groupOldWeight Γ x = centerWeight (g (f.symm x)) * ‖deriv (f.symm.trans g) x‖^2 at hf
  rw [hv] at hf
  have hn := reverse_transition_norm_product Γ f g (Or.inl ⟨p,rfl⟩) (Or.inr ⟨c,rfl⟩) z hz
  change ‖deriv (f.symm.trans g) x‖^2 * ‖deriv (g.symm.trans f) z‖^2 = 1 at hn
  change centerWeight z = groupOldWeight Γ x * ‖deriv (g.symm.trans f) z‖^2
  rw [hf,mul_assoc,hn,mul_one]

private theorem group_old_old_weight_cocycle (p q : OrbitSurface Γ) (z : ℂ)
    (hz : z ∈ ((oldFilledChart Γ p).symm.trans (oldFilledChart Γ q)).source) :
    groupOldWeight Γ z = groupOldWeight Γ (oldFilledChart Γ q ((oldFilledChart Γ p).symm z)) *
      ‖deriv ((oldFilledChart Γ p).symm.trans (oldFilledChart Γ q)) z‖^2 := by
  change z ∈ (oldFilledChart Γ p).target ∧
    (oldFilledChart Γ p).symm z ∈ (oldFilledChart Γ q).source at hz
  have hp : z ∈ (chartAt ℂ p).target := by simpa only [oldFilledChart_target] using hz.1
  have hq : (chartAt ℂ p).symm z ∈ (chartAt ℂ q).source := by
    apply (oldPoint_mem_oldChart_source Γ q _).mp
    simpa only [oldFilledChart_symm_apply] using hz.2
  have hfun : ((oldFilledChart Γ p).symm.trans (oldFilledChart Γ q) : ℂ → ℂ) =
      ((chartAt ℂ p).symm.trans (chartAt ℂ q) : ℂ → ℂ) := by
    funext w
    change oldFilledChart Γ q ((oldFilledChart Γ p).symm w) = _
    rw [oldFilledChart_symm_apply,oldFilledChart_oldPoint]
    rfl
  rw [hfun,oldFilledChart_symm_apply,oldFilledChart_oldPoint]
  exact old_old_weight_cocycle_from_factor Γ (groupModifiedOldFactor Γ) p q z ⟨hp,hq⟩

/-- Original coefficients at every actual point and in its original chart. -/
def groupPointCoefficient (p : FilledPoint Γ) (z : ℂ) : ℝ :=
  Sum.elim (fun _ => groupOldWeight Γ z) (fun _ => centerWeight z) p

theorem groupPointCoefficient_positive (p : FilledPoint Γ) (z : ℂ)
    (hz : z ∈ (chartAt ℂ p).target) : 0 < groupPointCoefficient Γ p z := by
  cases p with
  | inl q =>
    change z ∈ (oldFilledChart Γ q).target at hz
    exact groupOldWeight_positive Γ z (oldChart_target_im Γ q z
      (by simpa only [oldFilledChart_target] using hz))
  | inr _ => exact centerWeight_positive z

theorem groupPointCoefficient_smoothOn (p : FilledPoint Γ) :
    ContDiffOn ℝ (⊤:ℕ∞) (groupPointCoefficient Γ p) (chartAt ℂ p).target := by
  intro z hz
  cases p with
  | inl q =>
    change z ∈ (oldFilledChart Γ q).target at hz
    exact (groupOldWeight_smoothAt Γ z (oldChart_target_im Γ q z
      (by simpa only [oldFilledChart_target] using hz))).contDiffWithinAt
  | inr c =>
    change z ∈ (centerFilledChart Γ c).target at hz
    have hnorm : ‖z‖ < fillRadius := by simpa only [centerFilledChart_target,mem_ofPred_eq] using hz
    exact (centerWeight_smoothAt z hnorm.le).contDiffWithinAt

/-- All chart overlaps, including the true old / stock center seams. -/
theorem groupPointCoefficient_transition (p q : FilledPoint Γ) (z : ℂ)
    (hz : z ∈ ((chartAt ℂ p).symm.trans (chartAt ℂ q)).source) :
    groupPointCoefficient Γ p z =
      groupPointCoefficient Γ q ((chartAt ℂ q) ((chartAt ℂ p).symm z)) *
        ‖deriv ((chartAt ℂ p).symm.trans (chartAt ℂ q)) z‖^2 := by
  cases p with
  | inl p =>
    cases q with
    | inl q => exact group_old_old_weight_cocycle Γ p q z hz
    | inr c => exact group_old_center_weight_cocycle Γ p c z hz
  | inr c =>
    cases q with
    | inl q => exact group_center_old_weight_cocycle Γ c q z hz
    | inr d => exact group_center_center_weight_cocycle Γ c d z hz

private theorem exists_group_chart_cover :
    ∃ f : ℕ → FilledPoint Γ, ∀ p : FilledPoint Γ, ∃ i : ℕ, p ∈ (chartAt ℂ (f i)).source := by
  let : SecondCountableTopology (FilledPoint Γ) := filled_secondCountable Γ
  have hCover : (Set.univ : Set (FilledPoint Γ)) ⊆ ⋃ p : FilledPoint Γ, (chartAt ℂ p).source :=
    fun p _ => mem_iUnion.mpr ⟨p,mem_chart_source ℂ p⟩
  obtain ⟨S,hS,hCov⟩ := (isLindelof_univ : IsLindelof (Set.univ : Set (FilledPoint Γ))).elim_countable_subcover
    (fun p : FilledPoint Γ => (chartAt ℂ p).source) (fun p => (chartAt ℂ p).open_source) hCover
  let : Countable S := hS.to_subtype
  let p₀ := oldPoint Γ (OrbitSurface.projection Γ UpperHalfPlane.I)
  obtain ⟨p,hp,_⟩ := mem_iUnion₂.mp (hCov (mem_univ p₀))
  let : Nonempty S := ⟨⟨p,hp⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat S
  refine ⟨fun i => (f i).val,?_⟩
  intro p'
  obtain ⟨q,hq,hSrc⟩ := mem_iUnion₂.mp (hCov (mem_univ p'))
  obtain ⟨i,hi⟩ := hf ⟨q,hq⟩
  refine ⟨i,?_⟩
  change p' ∈ (chartAt ℂ (f i).val).source
  rw [hi]
  exact hSrc

private def groupChartBase : ℕ → FilledPoint Γ := (exists_group_chart_cover Γ).choose

/-- A countable cover by the original preferred charts on the same
literal filled carrier. No compactness assumption is needed. -/
def groupActualAtlas : CountableAtlas (FilledPoint Γ) where
  chart i := chartAt ℂ (groupChartBase Γ i)
  mem_atlas i := chart_mem_atlas ℂ (groupChartBase Γ i)
  cover := (exists_group_chart_cover Γ).choose_spec

/-- The canonical positive smooth tensor on the original filled surface. -/
def groupActualWeight : AtlasWeight (FilledPoint Γ) (groupActualAtlas Γ) where
  weight i := groupPointCoefficient Γ (groupChartBase Γ i)
  positive i z hz := groupPointCoefficient_positive Γ (groupChartBase Γ i) z hz
  continuous i := (groupPointCoefficient_smoothOn Γ (groupChartBase Γ i)).continuousOn
  transition i j z hz := groupPointCoefficient_transition Γ (groupChartBase Γ i) (groupChartBase Γ j) z hz

theorem groupActualWeight_smooth : SmoothWeight (FilledPoint Γ) (groupActualWeight Γ) :=
  fun i => groupPointCoefficient_smoothOn Γ (groupChartBase Γ i)

theorem groupActualAtlas_chart_weight (i : ℕ) : ∃ p : FilledPoint Γ,
    (groupActualAtlas Γ).chart i = chartAt ℂ p ∧
      (groupActualWeight Γ).weight i = groupPointCoefficient Γ p :=
  ⟨groupChartBase Γ i,rfl,rfl⟩

open WP.V5.Local.Representation (SurfaceGroup)
open WP.V5.Local.WPSource

/-- On a finite source, both constructions give literally the same
coefficient at every point in every original preferred chart. -/
theorem groupPointCoefficient_eq_pointCoefficient {G : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry G n) (p : FilledPoint C.lift.group) (z : ℂ) :
    letI : DiscreteTopology C.lift.group := C.discrete
    letI : IsCancelSMul C.lift.group ℍ := C.free
    groupPointCoefficient C.lift.group p z = pointCoefficient C p z := by
  let : DiscreteTopology C.lift.group := C.discrete
  let : IsCancelSMul C.lift.group ℍ := C.free
  cases p with
  | inr _ => rfl
  | inl q =>
    let x := OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z)
    change groupModifiedOldFactor C.lift.group x / z.im^2 = oldModifiedFactor C x / z.im^2
    rw [groupModifiedOldFactor_eq_oldModifiedFactor C]

open MeasureTheory WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.SourceCuspFilling

/-- The new countable atlas has exactly the same physical area on a finite
source, even when its chart enumeration differs from the original one. -/
theorem groupActualWeight_area_eq_filledModified {G : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry G n) :
    letI : DiscreteTopology C.lift.group := C.discrete
    letI : IsCancelSMul C.lift.group ℍ := C.free
    letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
    areaMeasure (groupActualWeight C.lift.group) = filledModifiedMeasure C := by
  let : DiscreteTopology C.lift.group := C.discrete
  let : IsCancelSMul C.lift.group ℍ := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  let : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
  apply derived_area_eq_of_local_maps (groupActualAtlas C.lift.group)
  intro i
  change Measure.map (chartAt ℂ (groupChartBase C.lift.group i)).symm
    (((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal
      (groupPointCoefficient C.lift.group (groupChartBase C.lift.group i) z))).restrict
        (chartAt ℂ (groupChartBase C.lift.group i)).target) =
      (filledModifiedMeasure C).restrict (chartAt ℂ (groupChartBase C.lift.group i)).source
  simp_rw [groupPointCoefficient_eq_pointCoefficient C]
  generalize groupChartBase C.lift.group i = p
  cases p with
  | inl q => exact (original_old_filled_chart_measurePreserving C q).map_eq
  | inr c =>
    let j := (sourceCuspEquiv C).symm c
    have hj : sourceCuspEquiv C j = c := (sourceCuspEquiv C).apply_symm_apply c
    have h := original_center_filled_chart_map C j
    rw [hj] at h
    exact h

end WP.V5.Spectral.FilledWeightCocycle
