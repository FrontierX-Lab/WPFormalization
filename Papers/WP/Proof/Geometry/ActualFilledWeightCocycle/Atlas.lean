import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.ReverseCenter
import Papers.WP.Proof.Geometry.NormalSourceCuspFilling.Compact
import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.Atlas

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.FilledCapWeight
open WP.V5.Geometry.ConformalNormal Set Filter IsManifold
open scoped UpperHalfPlane MatrixGroups _root_.Topology Manifold ContDiff
variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

private lemma old_filled_old_cocycle (p q : OrbitSurface C.lift.group) (z : ℂ)
    (hz : z ∈ ((oldFilledChart C.lift.group p).symm.trans (oldFilledChart C.lift.group q)).source) :
    oldWeight C z = oldWeight C ((oldFilledChart C.lift.group q) ((oldFilledChart C.lift.group p).symm z))*
      ‖deriv ((oldFilledChart C.lift.group p).symm.trans (oldFilledChart C.lift.group q)) z‖^2 := by
  change z ∈ (oldFilledChart C.lift.group p).target ∧
    (oldFilledChart C.lift.group p).symm z ∈ (oldFilledChart C.lift.group q).source at hz
  have hp : z ∈ (chartAt ℂ p).target := by simpa only [oldFilledChart_target] using hz.1
  have hq : (chartAt ℂ p).symm z ∈ (chartAt ℂ q).source := by
    apply (oldPoint_mem_oldChart_source C.lift.group q _).mp
    simpa only [oldFilledChart_symm_apply] using hz.2
  have hfun : ((oldFilledChart C.lift.group p).symm.trans (oldFilledChart C.lift.group q) : ℂ → ℂ) =
      ((chartAt ℂ p).symm.trans (chartAt ℂ q) : ℂ → ℂ) := by
    funext w
    change oldFilledChart C.lift.group q ((oldFilledChart C.lift.group p).symm w) = _
    rw [oldFilledChart_symm_apply,oldFilledChart_oldPoint]
    rfl
  rw [hfun,oldFilledChart_symm_apply,oldFilledChart_oldPoint]
  exact old_old_weight_cocycle C p q z ⟨hp,hq⟩

/-- Coefficients in the ORIGINAL preferred chart at every actual point.
Old and center charts retain their existing full domains. -/
def pointCoefficient (p : FilledPoint C.lift.group) (z : ℂ) : ℝ :=
  Sum.elim (fun _ => oldWeight C z) (fun _ => centerWeight z) p

lemma pointCoefficient_positive (p : FilledPoint C.lift.group) (z : ℂ)
    (hz : z ∈ (chartAt ℂ p).target) : 0 < pointCoefficient C p z := by
  cases p with
  | inl q =>
    change z ∈ (oldFilledChart C.lift.group q).target at hz
    exact oldWeight_positive C z (oldChart_target_im C.lift.group q z
      (by simpa only [oldFilledChart_target] using hz))
  | inr _ => exact centerWeight_positive z

lemma pointCoefficient_smoothOn (p : FilledPoint C.lift.group) :
    ContDiffOn ℝ (⊤:ℕ∞) (pointCoefficient C p) (chartAt ℂ p).target := by
  intro z hz
  cases p with
  | inl q =>
    change z ∈ (oldFilledChart C.lift.group q).target at hz
    exact (oldWeight_smoothAt C z (oldChart_target_im C.lift.group q z
      (by simpa only [oldFilledChart_target] using hz))).contDiffWithinAt
  | inr c =>
    change z ∈ (centerFilledChart C.lift.group c).target at hz
    have hnorm : ‖z‖ < fillRadius := by simpa only [centerFilledChart_target,Set.mem_ofPred_eq] using hz
    exact (centerWeight_smoothAt z hnorm.le).contDiffWithinAt

/-- All FOUR actual old/center chart cases satisfy the same metric law.
There is no compatibility field or same-genus substitution in this proof. -/
theorem pointCoefficient_transition (p q : FilledPoint C.lift.group) (z : ℂ)
    (hz : z ∈ ((chartAt ℂ p).symm.trans (chartAt ℂ q)).source) :
    pointCoefficient C p z = pointCoefficient C q ((chartAt ℂ q) ((chartAt ℂ p).symm z))*
      ‖deriv ((chartAt ℂ p).symm.trans (chartAt ℂ q)) z‖^2 := by
  cases p with
  | inl p =>
    cases q with
    | inl q => exact old_filled_old_cocycle C p q z hz
    | inr c =>
      let j := (sourceCuspEquiv C).symm c
      have hc : sourceCuspEquiv C j = c := (sourceCuspEquiv C).apply_symm_apply c
      have h := old_center_weight_cocycle C p j z
      rw [hc] at h
      exact h hz
  | inr c =>
    cases q with
    | inl q =>
      let j := (sourceCuspEquiv C).symm c
      have hc : sourceCuspEquiv C j = c := (sourceCuspEquiv C).apply_symm_apply c
      have h := center_old_weight_cocycle C j q z
      rw [hc] at h
      exact h hz
    | inr d => exact center_center_weight_cocycle C c d z hz

lemma exists_finite_original_chart_cover :
    ∃s : Finset (FilledPoint C.lift.group), ∀p : FilledPoint C.lift.group,
      ∃q ∈ s, p ∈ (chartAt ℂ q).source := by
  have := normal_source_filling_compact C
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun q : FilledPoint C.lift.group => (chartAt ℂ q).source) (fun q => (chartAt ℂ q).open_source)
    (fun p _ => mem_iUnion.mpr ⟨p,mem_chart_source ℂ p⟩)
  refine ⟨s,?_⟩
  intro p
  obtain ⟨q,hq⟩ := mem_iUnion.mp (hs (mem_univ p))
  obtain ⟨hm,hp⟩ := mem_iUnion.mp hq
  exact ⟨q,hm,hp⟩

def finiteOriginalCover : Finset (FilledPoint C.lift.group) := Classical.choose (exists_finite_original_chart_cover C)

lemma finiteOriginalCover_spec (p : FilledPoint C.lift.group) :
    ∃q ∈ finiteOriginalCover C, p ∈ (chartAt ℂ q).source := Classical.choose_spec (exists_finite_original_chart_cover C) p

/-- A genuine countable presentation of a finite subcover of the SAME
original atlas. Repeated fallback charts carry no extra area multiplicity. -/
def chartBase (i : ℕ) : FilledPoint C.lift.group := by
  classical
  exact if hi : i < (finiteOriginalCover C).card then
    (((finiteOriginalCover C).equivFin).symm ⟨i,hi⟩).val
    else oldPoint C.lift.group (OrbitSurface.projection C.lift.group UpperHalfPlane.I)

lemma chartBase_cover (p : FilledPoint C.lift.group) :
    ∃i : ℕ, p ∈ (chartAt ℂ (chartBase C i)).source := by
  classical
  obtain ⟨q,hq,hp⟩ := finiteOriginalCover_spec C p
  let t : finiteOriginalCover C := ⟨q,hq⟩
  let k := (finiteOriginalCover C).equivFin t
  have he : chartBase C k.val = q := by
    rw [chartBase,dite_eq_left k.isLt]
    exact congrArg Subtype.val ((finiteOriginalCover C).equivFin.symm_apply_apply t)
  exact ⟨k.val,by rwa [he]⟩

/-- Constructed normal atlas: every entry is literally an original chart,
and the actual compact source filling supplies its covering property. -/
def actualAtlas : CountableAtlas (FilledPoint C.lift.group) where
  chart i := chartAt ℂ (chartBase C i)
  mem_atlas i := chart_mem_atlas ℂ (chartBase C i)
  cover := chartBase_cover C

/-- The actual positive conformal metric coefficients, with their FULL
cocycle proved from the original physical point dictionaries. -/
def actualWeight : AtlasWeight (FilledPoint C.lift.group) (actualAtlas C) where
  weight i := pointCoefficient C (chartBase C i)
  positive i z hz := pointCoefficient_positive C (chartBase C i) z hz
  continuous i := (pointCoefficient_smoothOn C (chartBase C i)).continuousOn
  transition i j z hz := pointCoefficient_transition C (chartBase C i) (chartBase C j) z hz

theorem actualWeight_smooth : SmoothWeight (FilledPoint C.lift.group) (actualWeight C) :=
  fun i => pointCoefficient_smoothOn C (chartBase C i)
end WP.V5.Spectral.FilledWeightCocycle
