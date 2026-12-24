import Papers.WP.Proof.Analysis.Cohomology.SmoothForms
import Papers.WP.Proof.Geometry.OnePointComplexAtlas

/-! Smooth differential forms represented in the two actual charts of the
existing compactified complex line. Compatibility uses the genuine real Fréchet
derivative of the previously proved chart transition, not an assigned sign or
an abstract descent field. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveDeRham
open ProjectiveNodal SmoothForms Filter Set
open scoped ContDiff Topology

theorem lineOverlap_isOpen (i j : Bool) : IsOpen (lineOverlap i j) := by
  cases i <;> cases j <;> simp only [lineOverlap, ↓reduceIte]
  · exact isOpen_univ
  · exact isOpen_ne
  · exact isOpen_ne
  · exact isOpen_univ

theorem lineTransition_smoothAt (i j : Bool) (z : ℂ) (hz : z ∈ lineOverlap i j) :
    ContDiffAt ℝ ∞ (lineTransition i j) z := by
  cases i <;> cases j
  · exact contDiffAt_id
  · exact contDiffAt_id.inv hz
  · exact contDiffAt_id.inv hz
  · exact contDiffAt_id

/-- Coordinate pullback along the actual chart transition. -/
def transitionPullback (n : ℕ) (i j : Bool)
    (w : ℂ → ℂ [⋀^Fin n]→L[ℝ] ℂ) (z : ℂ) : ℂ [⋀^Fin n]→L[ℝ] ℂ :=
  (w (lineTransition i j z)).compContinuousLinearMap (fderiv ℝ (lineTransition i j) z)

/-- The form space of the actual two-chart atlas: both local forms are smooth
on all of their chart targets, and agree by the actual transition pullbacks. -/
def atlasForms (n : ℕ) : Submodule ℝ (Bool → smoothForms ℂ ℂ n) where
  carrier := {w | ∀ (i j : Bool) (z : ℂ), z ∈ lineOverlap i j →
    (w i).val z = transitionPullback n i j (w j).val z}
  zero_mem' := by
    intro i j z hz
    exact (_root_.map_zero (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (fderiv ℝ (lineTransition i j) z))).symm
  add_mem' := by
    intro a b ha hb i j z hz
    change (a i).val z + (b i).val z =
      transitionPullback n i j (fun z => (a j).val z + (b j).val z) z
    rw [ha i j z hz, hb i j z hz]
    exact (_root_.map_add (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (fderiv ℝ (lineTransition i j) z)) _ _).symm
  smul_mem' := by
    intro r a ha i j z hz
    change r • (a i).val z = transitionPullback n i j (fun z => r • (a j).val z) z
    rw [ha i j z hz]
    exact (_root_.map_smul (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (fderiv ℝ (lineTransition i j) z)) r _).symm

instance atlasForms_addCommGroup (n : ℕ) : AddCommGroup (atlasForms n) :=
  (atlasForms n).addCommGroup

theorem compatible {n : ℕ} (w : atlasForms n) (i j : Bool) (z : ℂ)
    (hz : z ∈ lineOverlap i j) :
    (w.val i).val z = transitionPullback n i j (w.val j).val z :=
  w.property i j z hz

/-- The coordinate formula is the pullback by the actual original chart maps. -/
theorem compatible_actual_charts {n : ℕ} (w : atlasForms n) (i j : Bool) (z : ℂ)
    (hz : z ∈ ((lineChart i).symm.trans (lineChart j)).source) :
    (w.val i).val z =
      ((w.val j).val (((lineChart i).symm.trans (lineChart j)) z)).compContinuousLinearMap
        (fderiv ℝ ((lineChart i).symm.trans (lineChart j)) z) := by
  have hz' : z ∈ lineOverlap i j := by rwa [lineChart_transition_source] at hz
  have he : (⇑((lineChart i).symm.trans (lineChart j))) =ᶠ[𝓝 z] lineTransition i j := by
    filter_upwards [(lineOverlap_isOpen i j).mem_nhds hz'] with x hx
    exact lineChart_transition_formula i j x hx
  rw [lineChart_transition_formula i j z hz', he.fderiv_eq]
  exact compatible w i j z hz'

theorem extDeriv_compatible {n : ℕ} (w : atlasForms n) (i j : Bool) (z : ℂ)
    (hz : z ∈ lineOverlap i j) :
    extDeriv (w.val i).val z =
      transitionPullback (n + 1) i j (extDeriv (w.val j).val) z := by
  have he : (w.val i).val =ᶠ[𝓝 z] transitionPullback n i j (w.val j).val := by
    filter_upwards [(lineOverlap_isOpen i j).mem_nhds hz] with x hx
    exact compatible w i j x hx
  rw [he.extDeriv_eq]
  exact extDeriv_pullback ((smooth ℂ ℂ (w.val j)).differentiable (by simp)).differentiableAt
    (lineTransition_smoothAt i j z hz) (by simp)

/-- The global exterior differential on the actual atlas-compatible forms. -/
def atlasDifferential (n : ℕ) : atlasForms n →ₗ[ℝ] atlasForms (n + 1) where
  toFun w := ⟨fun i => differential ℂ ℂ n (w.val i), extDeriv_compatible w⟩
  map_add' a b := by
    apply Subtype.ext
    funext i
    exact map_add (differential ℂ ℂ n) (a.val i) (b.val i)
  map_smul' r a := by
    apply Subtype.ext
    funext i
    exact map_smul (differential ℂ ℂ n) r (a.val i)

@[simp] theorem atlasDifferential_chart (n : ℕ) (w : atlasForms n) (i : Bool) :
    (atlasDifferential n w).val i = differential ℂ ℂ n (w.val i) := rfl

theorem atlasDifferential_squared (n : ℕ) (w : atlasForms n) :
    atlasDifferential (n + 1) (atlasDifferential n w) = 0 := by
  apply Subtype.ext
  funext i
  exact differential_squared ℂ ℂ n (w.val i)

end WP.Geometry.ProjectiveDeRham
