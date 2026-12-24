import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasDeRham
import Papers.WP.Proof.Analysis.Cohomology.ActualSmoothAlternatingPullback

/-! Smooth functors between open chart atlases pull compatible forms back
through the actual Fréchet derivatives of their chart representatives. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory Filter ContinuousAlternatingMap
open scoped ContDiff Topology

namespace WP.Geometry.Cohomology

variable {I J A B E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth morphism of the original chart opens and the original chart arrows. -/
structure OpenSmoothChartMap (C : OpenSmoothChartArrows I A E)
    (D : OpenSmoothChartArrows J B F) where
  onIndex : I → J
  onArrow : A → B
  onChart : I → E → F
  mapsChart : ∀ i, Set.MapsTo (onChart i) (C.chart i) (D.chart (onIndex i))
  smooth : ∀ i, ContDiffOn ℝ ∞ (onChart i) (C.chart i)
  source_eq : ∀ a, D.source (onArrow a) = onIndex (C.source a)
  target_eq : ∀ a, D.target (onArrow a) = onIndex (C.target a)
  mapsOverlap : ∀ a, Set.MapsTo (onChart (C.source a)) (C.overlap a) (D.overlap (onArrow a))
  commutes : ∀ a x, x ∈ C.overlap a →
    D.arrow (onArrow a) (onChart (C.source a) x) = onChart (C.target a) (C.arrow a x)

namespace OpenSmoothChartMap

variable {C : OpenSmoothChartArrows I A E} {D : OpenSmoothChartArrows J B F}
  (P : OpenSmoothChartMap C D)

private theorem derivative_commutes (a : A) {x : E} (hx : x ∈ C.overlap a) :
    (fderiv ℝ (D.arrow (P.onArrow a)) (P.onChart (C.source a) x)).comp
        (fderiv ℝ (P.onChart (C.source a)) x) =
      (fderiv ℝ (P.onChart (C.target a)) (C.arrow a x)).comp (fderiv ℝ (C.arrow a) x) := by
  have hSource := (P.smooth (C.source a)).contDiffAt
    ((C.chartOpen (C.source a)).mem_nhds (C.overlapSub a hx))
  have hTarget := (P.smooth (C.target a)).contDiffAt
    ((C.chartOpen (C.target a)).mem_nhds (C.mapsTo a hx))
  have hLeft := (D.smooth (P.onArrow a)).contDiffAt
    ((D.overlapOpen (P.onArrow a)).mem_nhds (P.mapsOverlap a hx))
  have hRight := (C.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx)
  have hEq : D.arrow (P.onArrow a) ∘ P.onChart (C.source a) =ᶠ[𝓝 x]
      P.onChart (C.target a) ∘ C.arrow a := by
    filter_upwards [(C.overlapOpen a).mem_nhds hx] with y hy
    exact P.commutes a y hy
  have hDerivative := hEq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hLeft.differentiableAt (by simp)) (hSource.differentiableAt (by simp)),
    fderiv_comp x (hTarget.differentiableAt (by simp)) (hRight.differentiableAt (by simp))]
    at hDerivative
  exact hDerivative

/-- Pull back an actual compatible smooth real form, with its original local domain. -/
def pullbackForm {n : ℕ} (α : D.forms n) : C.forms n := by
  let raw (i : I) (x : E) :=
    (α.val (P.onIndex i) (P.onChart i x)).compContinuousLinearMap (fderiv ℝ (P.onChart i) x)
  refine ⟨fun i => (C.chart i).indicator (raw i), ?_, ?_, ?_⟩
  · intro i
    have hComp := (α.property.1 (P.onIndex i)).comp (P.smooth i) (P.mapsChart i)
    have hD := ((contDiffOn_infty_iff_fderiv_of_isOpen (C.chartOpen i)).mp
      (P.smooth i)).2
    exact (contDiffOn_alternating_pullback _ _ hComp hD).congr
      fun _ hx => Set.indicator_of_mem hx _
  · intro i x hx
    exact Set.indicator_of_notMem hx _
  · intro a x hx
    dsimp only
    rw [Set.indicator_of_mem (C.overlapSub a hx), Set.indicator_of_mem (C.mapsTo a hx)]
    have hArrow := D.compatible α (P.onArrow a) (P.mapsOverlap a hx)
    rw [P.source_eq, P.target_eq, P.commutes a x hx] at hArrow
    unfold raw
    rw [hArrow]
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hD := congrArg (fun L : E →L[ℝ] F => L ∘ v) (P.derivative_commutes a hx)
    exact congrArg (α.val (P.onIndex (C.target a)) (P.onChart (C.target a) (C.arrow a x))) hD

theorem pullbackForm_apply {n : ℕ} (α : D.forms n) (i : I) {x : E}
    (hx : x ∈ C.chart i) : (P.pullbackForm α).val i x =
      (α.val (P.onIndex i) (P.onChart i x)).compContinuousLinearMap (fderiv ℝ (P.onChart i) x) := by
  let localForm : E → E [⋀^Fin n]→L[ℝ] ℝ := fun y =>
    (α.val (P.onIndex i) (P.onChart i y)).compContinuousLinearMap (fderiv ℝ (P.onChart i) y)
  change (C.chart i).indicator localForm x = localForm x
  exact Set.indicator_of_mem hx localForm

/-- Chart pullback commutes with the actual exterior differential. -/
theorem differential_pullbackForm {n : ℕ} (α : D.forms n) :
    C.differential n (P.pullbackForm α) = P.pullbackForm (D.differential n α) := by
  apply Subtype.ext
  funext i x
  by_cases hx : x ∈ C.chart i
  · rw [C.differential_apply _ i hx, P.pullbackForm_apply _ i hx,
      D.differential_apply _ _ (P.mapsChart i hx)]
    have hEq : (P.pullbackForm α).val i =ᶠ[𝓝 x] fun y =>
        (α.val (P.onIndex i) (P.onChart i y)).compContinuousLinearMap
          (fderiv ℝ (P.onChart i) y) := by
      filter_upwards [(C.chartOpen i).mem_nhds hx] with y hy
      exact P.pullbackForm_apply α i hy
    have hMap := (P.smooth i).contDiffAt ((C.chartOpen i).mem_nhds hx)
    have hForm := D.smoothAt α (P.onIndex i) (P.mapsChart i hx)
    rw [hEq.extDeriv_eq]
    exact extDeriv_pullback (hForm.differentiableAt (by simp)) hMap (by simp)
  · rw [(C.differential n (P.pullbackForm α)).property.2.1 i x hx,
      (P.pullbackForm (D.differential n α)).property.2.1 i x hx]

/-- The actual chart pullback is linear on compatible forms of each degree. -/
def pullbackFormLinear (n : ℕ) : D.forms n →ₗ[ℝ] C.forms n where
  toFun α := P.pullbackForm α
  map_add' α β := by
    apply Subtype.ext
    funext i x
    change (P.pullbackForm (α + β)).val i x =
      (P.pullbackForm α).val i x + (P.pullbackForm β).val i x
    by_cases hx : x ∈ C.chart i
    · rw [P.pullbackForm_apply _ i hx, P.pullbackForm_apply _ i hx, P.pullbackForm_apply _ i hx]
      exact _root_.map_add (compContinuousLinearMapCLM (fderiv ℝ (P.onChart i) x)) _ _
    · rw [(P.pullbackForm (α + β)).property.2.1 i x hx, (P.pullbackForm α).property.2.1 i x hx,
        (P.pullbackForm β).property.2.1 i x hx, add_zero]
  map_smul' c α := by
    apply Subtype.ext
    funext i x
    change (P.pullbackForm (c • α)).val i x = c • (P.pullbackForm α).val i x
    by_cases hx : x ∈ C.chart i
    · rw [P.pullbackForm_apply _ i hx, P.pullbackForm_apply _ i hx]
      exact _root_.map_smul (compContinuousLinearMapCLM (fderiv ℝ (P.onChart i) x)) c _
    · rw [(P.pullbackForm (c • α)).property.2.1 i x hx, (P.pullbackForm α).property.2.1 i x hx,
        smul_zero]

/-- Pullback is a cochain map between the original arrow-invariant de Rham complexes. -/
def pullbackCochain : D.deRham ⟶ C.deRham :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (P.pullbackFormLinear n)) (by
    intro n
    change ModuleCat.ofHom (P.pullbackFormLinear n) ≫ C.deRham.d n (n + 1) =
      D.deRham.d n (n + 1) ≫ ModuleCat.ofHom (P.pullbackFormLinear (n + 1))
    rw [show C.deRham.d n (n + 1) = ModuleCat.ofHom (C.differential n) from
        CochainComplex.of_d (fun k => ModuleCat.of ℝ (C.forms k))
          (fun k => ModuleCat.ofHom (C.differential k)) n,
      show D.deRham.d n (n + 1) = ModuleCat.ofHom (D.differential n) from
        CochainComplex.of_d (fun k => ModuleCat.of ℝ (D.forms k))
          (fun k => ModuleCat.ofHom (D.differential k)) n]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun form => P.differential_pullbackForm form)

/-- The actual pullback induced on the original real de Rham cohomology. -/
def pullbackCohomology (n : ℕ) : D.cohomology n →ₗ[ℝ] C.cohomology n :=
  (HomologicalComplex.homologyMap P.pullbackCochain n).hom

end OpenSmoothChartMap

end WP.Geometry.Cohomology
