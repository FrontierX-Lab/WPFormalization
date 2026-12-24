import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Real de Rham forms on open chart domains with smooth arrows. Separate
arrows between the same charts impose separate invariance conditions. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory ContinuousAlternatingMap Filter
open scoped ContDiff Topology

namespace WP.Geometry.Cohomology

variable {ι A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Open chart domains and smooth arrows defined on open parts of the charts. -/
structure OpenSmoothChartArrows (ι A E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  chart : ι → Set E
  chartOpen : ∀ i, IsOpen (chart i)
  source : A → ι
  target : A → ι
  overlap : A → Set E
  overlapOpen : ∀ a, IsOpen (overlap a)
  overlapSub : ∀ a, overlap a ⊆ chart (source a)
  arrow : A → E → E
  mapsTo : ∀ a, Set.MapsTo (arrow a) (overlap a) (chart (target a))
  smooth : ∀ a, ContDiffOn ℝ ∞ (arrow a) (overlap a)

namespace OpenSmoothChartArrows

variable (C : OpenSmoothChartArrows ι A E)

abbrev ModelForm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℝ] ℝ

/-- Real forms on each open extended by zero, compatible under the actual chart pullbacks. -/
def forms (n : ℕ) : Submodule ℝ (ι → E → ModelForm E n) where
  carrier := { form | (∀ i, ContDiffOn ℝ ∞ (form i) (C.chart i)) ∧
    (∀ i x, x ∉ C.chart i → form i x = 0) ∧
    (∀ a x, x ∈ C.overlap a → form (C.source a) x =
      (form (C.target a) (C.arrow a x)).compContinuousLinearMap (fderiv ℝ (C.arrow a) x)) }
  zero_mem' := by
    refine ⟨fun _ => contDiffOn_const, fun _ _ _ => rfl, ?_⟩
    intro a x _
    exact (_root_.map_zero (compContinuousLinearMapCLM (fderiv ℝ (C.arrow a) x))).symm
  add_mem' := by
    intro α β hα hβ
    refine ⟨fun i => (hα.1 i).add (hβ.1 i), ?_, ?_⟩
    · intro i x hx
      change α i x + β i x = 0
      rw [hα.2.1 i x hx, hβ.2.1 i x hx, add_zero]
    · intro a x hx
      change α (C.source a) x + β (C.source a) x =
        (α (C.target a) (C.arrow a x) + β (C.target a) (C.arrow a x)).compContinuousLinearMap
          (fderiv ℝ (C.arrow a) x)
      rw [hα.2.2 a x hx, hβ.2.2 a x hx]
      exact (map_add (compContinuousLinearMapCLM (fderiv ℝ (C.arrow a) x)) _ _).symm
  smul_mem' := by
    intro c α hα
    refine ⟨fun i => (hα.1 i).const_smul c, ?_, ?_⟩
    · intro i x hx
      change c • α i x = 0
      rw [hα.2.1 i x hx, smul_zero]
    · intro a x hx
      change c • α (C.source a) x =
        (c • α (C.target a) (C.arrow a x)).compContinuousLinearMap (fderiv ℝ (C.arrow a) x)
      rw [hα.2.2 a x hx]
      exact (map_smul (compContinuousLinearMapCLM (fderiv ℝ (C.arrow a) x)) c _).symm

theorem smoothAt {n : ℕ} (form : C.forms n) (i : ι) {x : E} (hx : x ∈ C.chart i) :
    ContDiffAt ℝ ∞ (form.val i) x :=
  (form.property.1 i).contDiffAt ((C.chartOpen i).mem_nhds hx)

theorem compatible {n : ℕ} (form : C.forms n) (a : A) {x : E} (hx : x ∈ C.overlap a) :
    form.val (C.source a) x =
      (form.val (C.target a) (C.arrow a x)).compContinuousLinearMap (fderiv ℝ (C.arrow a) x) :=
  form.property.2.2 a x hx

private theorem extDeriv_compatible {n : ℕ} (form : C.forms n) (a : A) {x : E}
    (hx : x ∈ C.overlap a) :
    extDeriv (form.val (C.source a)) x =
      (extDeriv (form.val (C.target a)) (C.arrow a x)).compContinuousLinearMap
        (fderiv ℝ (C.arrow a) x) := by
  have hEq : form.val (C.source a) =ᶠ[𝓝 x] fun y =>
      (form.val (C.target a) (C.arrow a y)).compContinuousLinearMap (fderiv ℝ (C.arrow a) y) := by
    filter_upwards [(C.overlapOpen a).mem_nhds hx] with y hy
    exact C.compatible form a hy
  have hTarget := C.smoothAt form (C.target a) (C.mapsTo a hx)
  have hArrow := (C.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx)
  rw [hEq.extDeriv_eq]
  exact extDeriv_pullback (hTarget.differentiableAt (by simp)) hArrow (by simp)

/-- The genuine chartwise exterior differential on the compatible forms. -/
def differential (n : ℕ) : C.forms n →ₗ[ℝ] C.forms (n + 1) where
  toFun form := ⟨fun i => (C.chart i).indicator (extDeriv (form.val i)), by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hD : ContDiffOn ℝ ∞ (extDeriv (form.val i)) (C.chart i) :=
        (alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp_contDiffOn
          ((form.property.1 i).fderiv_of_isOpen (C.chartOpen i) (by simp))
      exact hD.congr fun _ hx => Set.indicator_of_mem hx _
    · intro i x hx
      exact Set.indicator_of_notMem hx _
    · intro a x hx
      change (C.chart (C.source a)).indicator (extDeriv (form.val (C.source a))) x =
        ((C.chart (C.target a)).indicator (extDeriv (form.val (C.target a)))
          (C.arrow a x)).compContinuousLinearMap (fderiv ℝ (C.arrow a) x)
      rw [Set.indicator_of_mem (C.overlapSub a hx), Set.indicator_of_mem (C.mapsTo a hx)]
      exact C.extDeriv_compatible form a hx⟩
  map_add' α β := by
    apply Subtype.ext
    funext i x
    change (C.chart i).indicator (extDeriv (α.val i + β.val i)) x =
      (C.chart i).indicator (extDeriv (α.val i)) x + (C.chart i).indicator (extDeriv (β.val i)) x
    by_cases hx : x ∈ C.chart i
    · simp only [Set.indicator_of_mem hx]
      exact extDeriv_add ((C.smoothAt α i hx).differentiableAt (by simp))
        ((C.smoothAt β i hx).differentiableAt (by simp))
    · simp [Set.indicator_of_notMem hx]
  map_smul' c α := by
    apply Subtype.ext
    funext i x
    change (C.chart i).indicator (extDeriv (c • α.val i)) x =
      c • (C.chart i).indicator (extDeriv (α.val i)) x
    by_cases hx : x ∈ C.chart i
    · simp only [Set.indicator_of_mem hx, extDeriv_smul]
    · simp [Set.indicator_of_notMem hx]

theorem differential_apply {n : ℕ} (form : C.forms n) (i : ι) {x : E} (hx : x ∈ C.chart i) :
    (C.differential n form).val i x = extDeriv (form.val i) x := Set.indicator_of_mem hx _

theorem differential_comp_eq_zero (n : ℕ) :
    (C.differential (n + 1)).comp (C.differential n) = 0 := by
  apply LinearMap.ext
  intro form
  apply Subtype.ext
  funext i x
  by_cases hx : x ∈ C.chart i
  · change (C.differential (n + 1) (C.differential n form)).val i x = 0
    rw [C.differential_apply (C.differential n form) i hx]
    have hEq : (C.differential n form).val i =ᶠ[𝓝 x] extDeriv (form.val i) := by
      filter_upwards [(C.chartOpen i).mem_nhds hx] with y hy
      exact C.differential_apply form i hy
    rw [hEq.extDeriv_eq]
    exact extDeriv_extDeriv_apply (C.smoothAt form i hx) (by simp)
  · exact (C.differential (n + 1) (C.differential n form)).property.2.1 i x hx

/-- The real de Rham cochain complex compatible with every chart arrow. -/
def deRham : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℝ (C.forms n))
    (fun n => ModuleCat.ofHom (C.differential n)) fun n =>
      ModuleCat.hom_ext (C.differential_comp_eq_zero n)

/-- Real cohomology of the chart domains and their arrows. -/
def cohomology (n : ℕ) : ModuleCat ℝ := C.deRham.homology n

end OpenSmoothChartArrows

end WP.Geometry.Cohomology
