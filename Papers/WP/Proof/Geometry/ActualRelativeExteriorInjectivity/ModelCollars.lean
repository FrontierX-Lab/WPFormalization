import Papers.WP.Proof.Geometry.ActualRelativeExterior.Closure
import Papers.WP.Proof.Critical.PantsClusterJordan
import Mathlib.Analysis.SpecialFunctions.Exp

/-! OWN half-collar construction from the EXACT relative disk/annulus/cusp
models. The maps are continuous and injective; no inverse continuity or
openness is assumed. Their positive part lies in the actual component. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.CollarInjectivity
open Set WP.V5.Stage1.SupportRelativeCandidate
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Critical.PantsCluster

abbrev Ray := Ici (0 : ℝ)

def decay (t : Ray) : ℝ := Real.exp (-t.val)
lemma decay_pos (t : Ray) : 0 < decay t := Real.exp_pos _
lemma decay_le_one (t : Ray) : decay t ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.property)
lemma decay_lt_one {t : Ray} (ht : 0 < t.val) : decay t < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
lemma decay_injective : Function.Injective decay := by
  intro t s h
  exact Subtype.ext (neg_injective (Real.exp_injective h))
lemma decay_continuous : Continuous decay := by unfold decay; fun_prop

lemma norm_circle (z : LoopCircle) : ‖(loopCircleHomeomorphSphere z).val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using (loopCircleHomeomorphSphere z).property

def diskValue (z : LoopCircle × Ray) : ℂ :=
  decay z.2 • (loopCircleHomeomorphSphere z.1).val

lemma diskValue_norm (z : LoopCircle × Ray) : ‖diskValue z‖ = decay z.2 := by
  simp only [diskValue, norm_smul, Real.norm_eq_abs, abs_of_pos (decay_pos _), norm_circle, mul_one]

lemma diskValue_continuous : Continuous diskValue :=
  (decay_continuous.comp continuous_snd).smul
    (continuous_subtype_val.comp (loopCircleHomeomorphSphere.continuous.comp continuous_fst))

lemma diskValue_injective : Function.Injective diskValue := by
  intro z w h
  have ht : z.2 = w.2 := decay_injective
    ((diskValue_norm z).symm.trans ((congrArg norm h).trans (diskValue_norm w)))
  have hs : decay z.2 • (loopCircleHomeomorphSphere z.1).val =
      decay z.2 • (loopCircleHomeomorphSphere w.1).val := by
    simpa only [diskValue, ← ht] using h
  have hu : IsUnit (decay z.2) := isUnit_iff_ne_zero.mpr (ne_of_gt (decay_pos _))
  have hc := hu.smul_left_cancel.mp hs
  exact Prod.ext (loopCircleHomeomorphSphere.injective (Subtype.ext hc)) ht

def diskCoordinate (z : LoopCircle × Ray) : ClosedDisk :=
  ⟨diskValue z, by
    change dist (diskValue z) 0 ≤ 1
    rw [dist_zero_right, diskValue_norm]
    exact decay_le_one _⟩

lemma diskCoordinate_continuous : Continuous diskCoordinate := diskValue_continuous.subtype_mk _
lemma diskCoordinate_injective : Function.Injective diskCoordinate := by
  intro z w h
  exact diskValue_injective (congrArg Subtype.val h)
lemma diskCoordinate_zero (z : LoopCircle) :
    (diskCoordinate (z, ⟨0, by simp⟩)).val = (loopCircleHomeomorphSphere z).val := by
  simp only [diskCoordinate, diskValue, decay, neg_zero, Real.exp_zero, one_smul]
lemma diskCoordinate_boundary_range :
    range (fun z : LoopCircle => diskCoordinate (z, ⟨0, by simp⟩)) =
      {q : ClosedDisk | dist q.val 0 = 1} := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    change dist (diskCoordinate (z, ⟨0, by simp⟩)).val 0 = 1
    rw [diskCoordinate_zero]
    exact (loopCircleHomeomorphSphere z).property
  · intro hq
    obtain ⟨z, hz⟩ := loopCircleHomeomorphSphere.surjective ⟨q.val, hq⟩
    refine ⟨z, Subtype.ext ?_⟩
    exact (diskCoordinate_zero z).trans (congrArg Subtype.val hz)

def intervalCoordinate (t : Ray) : unitInterval :=
  ⟨1 - decay t, by constructor <;> linarith [decay_pos t, decay_le_one t]⟩
lemma intervalCoordinate_continuous : Continuous intervalCoordinate :=
  (continuous_const.sub decay_continuous).subtype_mk _
lemma intervalCoordinate_injective : Function.Injective intervalCoordinate := by
  intro t s h
  apply decay_injective
  have he := congrArg Subtype.val h
  change 1 - decay t = 1 - decay s at he
  linarith
lemma intervalCoordinate_zero : intervalCoordinate ⟨0, by simp⟩ = 0 := by
  apply Subtype.ext
  change 1 - Real.exp (-(0 : ℝ)) = 0
  simp only [neg_zero, Real.exp_zero, sub_self]

/-- Genuine relative DISK half-collar. Its infinite end approaches the
removed center; the image is not asserted closed or open. -/
theorem relativeDisk_half_collar {X : Type} [TopologicalSpace X] {V A : Set X}
    (h : RelativeDisk V A) :
    ∃ p : C(LoopCircle × Ray, X), Function.Injective p ∧
      range (fun z => p (z, ⟨0, by simp⟩)) = A ∧
      ∀ z, 0 < z.2.val → p z ∈ V := by
  obtain ⟨e, hi, hb⟩ := h
  let p : C(LoopCircle × Ray, X) := ⟨fun z => (e (diskCoordinate z)).val,
    continuous_subtype_val.comp (e.continuous.comp diskCoordinate_continuous)⟩
  refine ⟨p, Subtype.val_injective.comp (e.injective.comp diskCoordinate_injective), ?_, ?_⟩
  · change range ((fun q => (e q).val) ∘ (fun z => diskCoordinate (z, ⟨0, by simp⟩))) = A
    rw [range_comp, diskCoordinate_boundary_range]
    exact hb
  · intro z hz
    apply hi.subset
    refine ⟨diskCoordinate z, ?_, rfl⟩
    change dist (diskValue z) 0 < 1
    rw [dist_zero_right, diskValue_norm]
    exact decay_lt_one hz

/-- Genuine relative PHYSICAL ANNULUS half-collar, excluding its far
physical endpoint; that endpoint is never identified with the attaching one. -/
theorem relativeAnnulus_half_collar {X : Type} [TopologicalSpace X] {V A B : Set X}
    (h : RelativeBoundaryAnnulus V A B) :
    ∃ p : C(LoopCircle × Ray, X), Function.Injective p ∧
      range (fun z => p (z, ⟨0, by simp⟩)) = A ∧
      ∀ z, 0 < z.2.val → p z ∈ V := by
  obtain ⟨e, hi, hb, _⟩ := h
  let r : LoopCircle × Ray → LoopCircle × unitInterval := fun z => (z.1, intervalCoordinate z.2)
  have hr : Continuous r := continuous_fst.prodMk (intervalCoordinate_continuous.comp continuous_snd)
  have hri : Function.Injective r := by
    intro z w h
    exact Prod.ext (congrArg (fun q : LoopCircle × unitInterval => q.1) h)
      (intervalCoordinate_injective (congrArg (fun q : LoopCircle × unitInterval => q.2) h))
  let p : C(LoopCircle × Ray, X) := ⟨fun z => (e (r z)).val,
    continuous_subtype_val.comp (e.continuous.comp hr)⟩
  refine ⟨p, Subtype.val_injective.comp (e.injective.comp hri), ?_, ?_⟩
  · simpa only [p, ContinuousMap.coe_mk, r, intervalCoordinate_zero] using hb
  · intro z hz
    apply hi.subset
    refine ⟨r z, ?_, rfl⟩
    change 0 < 1 - decay z.2
    linarith [decay_lt_one hz]

/-- The exact already proper CUSP model gives its literal half-collar. -/
theorem relativeCusp_half_collar {X : Type} [TopologicalSpace X] {V A : Set X}
    (h : RelativeCusp V A) :
    ∃ p : C(LoopCircle × Ray, X), Function.Injective p ∧
      range (fun z => p (z, ⟨0, by simp⟩)) = A ∧
      ∀ z, 0 < z.2.val → p z ∈ V := by
  obtain ⟨e, hi, hb⟩ := h
  refine ⟨⟨fun z => (e z).val, continuous_subtype_val.comp e.continuous⟩,
    Subtype.val_injective.comp e.injective, hb, ?_⟩
  intro z hz
  exact hi.subset ⟨z, hz, rfl⟩

/-- OWN half-collar supplier for all three EXACT adopted relative cases. -/
theorem relative_cases_half_collar {X : Type} [TopologicalSpace X] {V A : Set X}
    {b : ℕ} {B : Fin b → Set X}
    (h : RelativeDisk V A ∨ (∃ j, RelativeBoundaryAnnulus V A (B j)) ∨ RelativeCusp V A) :
    ∃ p : C(LoopCircle × Ray, X), Function.Injective p ∧
      range (fun z => p (z, ⟨0, by simp⟩)) = A ∧
      ∀ z, 0 < z.2.val → p z ∈ V := by
  rcases h with hd | ⟨j, ha⟩ | hc
  · exact relativeDisk_half_collar hd
  · exact relativeAnnulus_half_collar ha
  · exact relativeCusp_half_collar hc

end WP.V5.Stage1.CollarInjectivity
