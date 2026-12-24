import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.Area
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Original chart area, real smooth charts, and compact chart localization. -/

noncomputable section

section

set_option autoImplicit false
open Function Set
open scoped Manifold ContDiff

namespace WP.V5.Spectral.NormalWeakH1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
variable [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- The transition on exactly the original intersection of the two chart sources. -/
theorem analytic_atlas_transition
    {e e' : OpenPartialHomeomorph M ℂ}
    (he : e ∈ atlas ℂ M) (he' : e' ∈ atlas ℂ M) :
    ContDiffOn ℂ ω (e.symm.trans e') (e.symm.trans e').source := by
  have hc : e.symm.trans e' ∈ contDiffGroupoid ω 𝓘(ℂ, ℂ) :=
    IsManifold.compatible_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
      (IsManifold.subset_maximalAtlas he')
  simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    id_comp, comp_id, range_id, preimage_id, inter_univ] using hc.1

/-- Restrict the analytic transition derivative to scalars ℝ without changing the atlas. -/
theorem real_smooth_atlas_transition
    {e e' : OpenPartialHomeomorph M ℂ}
    (he : e ∈ atlas ℂ M) (he' : e' ∈ atlas ℂ M) :
    ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source :=
  ((analytic_atlas_transition he he').of_le (show (∞ : ℕ∞ω) ≤ ω from le_top)).restrict_scalars ℝ

/-- The original complex charted space is smooth on the real scalar model. -/
theorem isManifold_real_of_complex_analytic : IsManifold 𝓘(ℝ, ℂ) ∞ M := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id,
    range_id, preimage_id, inter_univ] using real_smooth_atlas_transition he he'

end WP.V5.Spectral.NormalWeakH1

end

section

set_option autoImplicit false

namespace WP.V5.Spectral.NormalWeakH1

/-- A holomorphic derivative acts on the underlying real plane by complex multiplication. -/
theorem real_fderiv_eq_complex_mul {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z) :
    fderiv ℝ f z =
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ := by
  apply HasFDerivAt.fderiv
  exact (h.hasDerivAt.hasFDerivAt).restrictScalars ℝ

/-- The ordinary real change-of-variables determinant on a holomorphic overlap. -/
theorem abs_det_real_fderiv_eq_norm_sq {f : ℂ → ℂ} {z : ℂ}
    (h : DifferentiableAt ℂ f z) : |(fderiv ℝ f z).det| = ‖deriv f z‖ ^ 2 := by
  have hDet : (fderiv ℝ f z).det = ‖deriv f z‖ ^ 2 := by
    rw [real_fderiv_eq_complex_mul h]
    simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
      Complex.normSq_eq_norm_sq]
  rw [hDet, abs_of_nonneg (sq_nonneg _)]

private theorem real_covector_apply (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L Complex.I := by
  have h : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  nth_rw 1 [h]
  rw [map_add, map_smul, map_smul]
  rfl

/-- Squared real covector components acquire exactly the same factor as the area Jacobian. -/
theorem real_covector_mul_norm_sq (L : ℂ →L[ℝ] ℝ) (a : ℂ) :
    (L a)^2 + (L (a * Complex.I))^2 =
      ‖a‖^2 * ((L 1)^2 + (L Complex.I)^2) := by
  rw [real_covector_apply L a, real_covector_apply L (a * Complex.I)]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_sub, add_zero]
  ring

end WP.V5.Spectral.NormalWeakH1

end

section

set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace WP.V5.Spectral.NormalWeakH1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
variable [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- Transport one actual chart's weighted mass to another on any measurable
subset of their overlap. The weight hypothesis is exactly the atlas weight
transition, and the integrand is one function on the underlying carrier. -/
theorem conformal_overlap_lintegral
    {e e' : OpenPartialHomeomorph M ℂ}
    (he : e ∈ atlas ℂ M) (he' : e' ∈ atlas ℂ M)
    (w w' : ℂ → ℝ)
    (hw' : ∀ z ∈ e'.target, 0 ≤ w' z)
    (hWeight : ∀ z ∈ (e.symm.trans e').source,
      w z = w' (e' (e.symm z)) * ‖deriv (e.symm.trans e') z‖ ^ 2)
    (F : M → ℝ≥0∞) {S : Set ℂ} (hSm : MeasurableSet S)
    (hS : S ⊆ (e.symm.trans e').source) :
    (∫⁻ z in (e.symm.trans e') '' S, ENNReal.ofReal (w' z) * F (e'.symm z)) =
      ∫⁻ z in S, ENNReal.ofReal (w z) * F (e.symm z) := by
  let T := e.symm.trans e'
  have hT := analytic_atlas_transition he he'
  have hd (z : ℂ) (hz : z ∈ S) : DifferentiableAt ℂ T z :=
    (hT.differentiableOn (by simp) z (hS hz)).differentiableAt (T.open_source.mem_nhds (hS hz))
  have hdR (z : ℂ) (hz : z ∈ S) : HasFDerivWithinAt T (fderiv ℝ T z) S z := by
    rw [real_fderiv_eq_complex_mul (hd z hz)]
    exact (((hd z hz).hasDerivAt.hasFDerivAt).restrictScalars ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm hdR (T.injOn.mono hS)]
  apply setLIntegral_congr_fun hSm
  intro z hz
  have hzT : z ∈ T.source := hS hz
  have hz' : e.symm z ∈ e'.source := by
    have hx : z ∈ e.symm.source ∩ e.symm ⁻¹' e'.source := by
      simpa only [T, OpenPartialHomeomorph.trans_source] using hzT
    exact hx.2
  have hInv : e'.symm (T z) = e.symm z := e'.left_inv hz'
  change ENNReal.ofReal |(fderiv ℝ T z).det| *
    (ENNReal.ofReal (w' (T z)) * F (e'.symm (T z))) =
      ENNReal.ofReal (w z) * F (e.symm z)
  have hwT : 0 ≤ w' (T z) := hw' _ (e'.map_source hz')
  have hWT : w z = w' (T z) * ‖deriv T z‖ ^ 2 := hWeight z hzT
  rw [hInv, abs_det_real_fderiv_eq_norm_sq (hd z hz), ← mul_assoc,
    mul_comm (ENNReal.ofReal (‖deriv T z‖ ^ 2)) (ENNReal.ofReal (w' (T z))),
    ← ENNReal.ofReal_mul hwT, ← hWT]

end WP.V5.Spectral.NormalWeakH1

end

section

set_option autoImplicit false
open Set MeasureTheory
open scoped ContDiff ENNReal Manifold

namespace WP.V5.Spectral.NormalWeakH1

open WP.V5.Geometry.ConformalNormal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [MeasurableSpace M] [BorelSpace M]
variable [IsManifold 𝓘(ℂ, ℂ) ω M]
variable (A : CountableAtlas M) (w : AtlasWeight M A)

omit [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
private theorem chart_target_inter_preimage_measurable
    (e : OpenPartialHomeomorph M ℂ) {S : Set M} (hS : MeasurableSet S) :
    MeasurableSet (e.target ∩ e.symm ⁻¹' S) := by
  classical
  let f := e.target.piecewise (e.symm : ℂ → M) (fun _ => e.symm 0)
  have hf : Measurable f :=
    e.continuousOn_symm.measurable_piecewise continuousOn_const e.open_target.measurableSet
  have hEq : e.target ∩ f ⁻¹' S = e.target ∩ e.symm ⁻¹' S := by
    ext z
    constructor <;> rintro ⟨hz, h⟩
    · exact ⟨hz,by simpa only [f,Set.mem_preimage,piecewise_eq_of_mem _ _ _ hz] using h⟩
    · exact ⟨hz,by simpa only [f,Set.mem_preimage,piecewise_eq_of_mem _ _ _ hz] using h⟩
  rw [← hEq]
  exact e.open_target.measurableSet.inter (hS.preimage hf)

omit [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] in
private theorem chart_image_measurable (e : OpenPartialHomeomorph M ℂ)
    {S : Set M} (hS : MeasurableSet S) (hSub : S ⊆ e.source) :
    MeasurableSet (e '' S) := by
  have hEq : e '' S = e.target ∩ e.symm ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨e.map_source (hSub hp), by rw [Set.mem_preimage,e.left_inv (hSub hp)]; exact hp⟩
    · rintro ⟨hz,hzS⟩
      exact ⟨e.symm z,hzS,e.right_inv hz⟩
  rw [hEq]
  exact chart_target_inter_preimage_measurable e hS

/-- The same countable-cell area expressed in any original atlas chart. -/
theorem normal_area_apply_chart (j : ℕ) {S : Set M}
    (hS : MeasurableSet S) (hSub : S ⊆ (A.chart j).source) :
    areaMeasure w S = coordinateArea w j ((A.chart j) '' S) := by
  classical
  let e := A.chart j
  let μ := coordinateArea w j
  let V := fun i : ℕ => e '' (S ∩ chartCell A i)
  have hV (i : ℕ) : MeasurableSet (V i) :=
    chart_image_measurable e (hS.inter (chartCell_measurable A i))
      (fun _ hx => hSub hx.1)
  have hDis : Pairwise (Function.onFun Disjoint V) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨x,hx,hzx⟩ ⟨y,hy,hzy⟩
    have hxy := e.injOn (hSub hx.1) (hSub hy.1) (hzx.trans hzy.symm)
    exact Set.disjoint_left.mp (chartCell_pairwiseDisjoint A hij) hx.2 (hxy.symm ▸ hy.2)
  have hUnion : e '' S = ⋃ i, V i := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mem_iUnion.mpr ⟨chartIndex A x,x,⟨hx,point_mem_first_cell A x⟩,rfl⟩
    · intro hz
      obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hz
      exact ⟨x,hx.1,rfl⟩
  change areaMeasure w S = μ (e '' S)
  rw [areaMeasure_apply w S hS,hUnion,measure_iUnion hDis hV]
  apply tsum_congr
  intro i
  let f := A.chart i
  let g := f.symm.trans e
  let T := coordinateCell A i ∩ f.symm ⁻¹' S
  have hT : MeasurableSet T := by
    have hh : coordinateCell A i ⊆ f.target := coordinateCell_subset A i
    have heq : T = coordinateCell A i ∩ (f.target ∩ f.symm ⁻¹' S) := by
      ext z
      exact ⟨fun h => ⟨h.1,hh h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [heq]
    exact (coordinateCell_measurable A i).inter (chart_target_inter_preimage_measurable f hS)
  have hInside : T ⊆ g.source := fun _ hz => ⟨coordinateCell_subset A i hz.1,hSub hz.2⟩
  have hImage : g '' T = V i := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      let x := f.symm y
      have hyT : y ∈ f.target := coordinateCell_subset A i hy.1
      have hx : x ∈ f.source := f.map_target hyT
      have hxC : x ∈ chartCell A i := (coordinateCell_at A i x hx).mp
        (by change f (f.symm y) ∈ _; rw [f.right_inv hyT]; exact hy.1)
      exact ⟨x,⟨hy.2,hxC⟩,rfl⟩
    · rintro ⟨x,⟨hxS,hxC⟩,rfl⟩
      have hx : x ∈ f.source := hxC.1
      refine ⟨f x,⟨(coordinateCell_at A i x hx).mpr hxC,?_⟩,?_⟩
      · change f.symm (f x) ∈ S
        rwa [f.left_inv hx]
      · change e (f.symm (f x)) = e x
        rw [f.left_inv hx]
  have hJ := conformal_overlap_lintegral (A.mem_atlas i) (A.mem_atlas j)
    (w.weight i) (w.weight j) (fun _ hz ↦ (w.positive j _ hz).le)
    (w.transition i j) (1 : M → ℝ≥0∞) hT hInside
  rw [hImage] at hJ
  simp only [Pi.one_apply, mul_one] at hJ
  change ((coordinateArea w i).restrict (coordinateCell A i)) (f.symm ⁻¹' S) = μ (V i)
  rw [Measure.restrict_apply' (coordinateCell_measurable A i), coordinateArea,
    inter_comm (f.symm ⁻¹' S) (coordinateCell A i), withDensity_apply _ hT]
  change (∫⁻ z in T, ENNReal.ofReal (w.weight i z)) = _
  rw [show μ (V i) = ∫⁻ z in V i, ENNReal.ofReal (w.weight j z) from
    withDensity_apply _ (hV i)]
  exact hJ.symm

/-- The inverse of an original chart transports its literal coordinate area
to the restriction of the same area measure on the carrier. -/
theorem normal_area_chart_map (j : ℕ) :
    let e := A.chart j
    let μ := coordinateArea w j
    (μ.restrict e.target).map e.symm = (areaMeasure w).restrict e.source := by
  intro e μ
  have hMap : AEMeasurable e.symm (μ.restrict e.target) :=
    e.continuousOn_symm.aemeasurable e.open_target.measurableSet
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply_of_aemeasurable hMap hS,
    Measure.restrict_apply' e.open_target.measurableSet,Measure.restrict_apply hS,
    normal_area_apply_chart A w j (hS.inter e.open_source.measurableSet) inter_subset_right]
  change μ (e.symm ⁻¹' S ∩ e.target) = μ (e '' (S ∩ e.source))
  congr 1
  ext z
  constructor
  · rintro ⟨hz,hzT⟩
    exact ⟨e.symm z,⟨hz,e.map_target hzT⟩,e.right_inv hzT⟩
  · rintro ⟨x,⟨hx,hxS⟩,rfl⟩
    exact ⟨by rw [Set.mem_preimage,e.left_inv hxS]; exact hx,e.map_source hxS⟩


/-- The inverse chart on its original open domain is a measurable embedding
from the target subtype, with the exact original transported measure. -/
private theorem original_chart_subtype_transport (j : ℕ) :
    let e := A.chart j
    let ν := (coordinateArea w j).comap (Subtype.val : e.target → ℂ)
    let F : e.target → M := fun z ↦ e.symm z
    MeasurableEmbedding F ∧ ν.map F = (areaMeasure w).restrict e.source := by
  intro e ν F
  have hEmb : MeasurableEmbedding F :=
    (MeasurableEmbedding.subtype_coe e.open_source.measurableSet).comp
      e.symm.toHomeomorphSourceTarget.toMeasurableEquiv.measurableEmbedding
  refine ⟨hEmb, ?_⟩
  have hCoe : ν.map (Subtype.val : e.target → ℂ) =
      (coordinateArea w j).restrict e.target :=
    map_comap_subtype_coe e.open_target.measurableSet _
  have hMap : AEMeasurable e.symm (ν.map (Subtype.val : e.target → ℂ)) := by
    rw [hCoe]
    exact e.continuousOn_symm.aemeasurable e.open_target.measurableSet
  rw [show F = e.symm ∘ Subtype.val from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hMap measurable_subtype_coe.aemeasurable, hCoe]
  exact normal_area_chart_map A w j

/-- Transport an arbitrary a.e. chart assertion, including assertions involving
the actual weak representatives. -/
theorem normal_area_chart_ae_iff (j : ℕ) (P : M → Prop) :
    let e := A.chart j
    (∀ᵐ p ∂(areaMeasure w).restrict e.source, P p) ↔
      ∀ᵐ z ∂(coordinateArea w j).restrict e.target, P (e.symm z) := by
  intro e
  let ν := (coordinateArea w j).comap (Subtype.val : e.target → ℂ)
  have hCoe : ν.map (Subtype.val : e.target → ℂ) =
      (coordinateArea w j).restrict e.target :=
    map_comap_subtype_coe e.open_target.measurableSet _
  obtain ⟨hEmb, hMap⟩ := original_chart_subtype_transport A w j
  change MeasurableEmbedding (fun z : e.target ↦ e.symm z) at hEmb
  change ν.map (fun z : e.target ↦ e.symm z) = _ at hMap
  rw [← hMap, hEmb.ae_map_iff, ← hCoe,
    (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).ae_map_iff]

/-- Integrate a nonnegative function through the same original chart, without
requiring the chosen representative to be measurable everywhere. -/
theorem normal_area_chart_lintegral (j : ℕ) (P : M → ℝ≥0∞) :
    let e := A.chart j
    (∫⁻ p in e.source, P p ∂areaMeasure w) =
      ∫⁻ z in e.target, P (e.symm z) ∂coordinateArea w j := by
  intro e
  let ν := (coordinateArea w j).comap (Subtype.val : e.target → ℂ)
  have hCoe : ν.map (Subtype.val : e.target → ℂ) =
      (coordinateArea w j).restrict e.target :=
    map_comap_subtype_coe e.open_target.measurableSet _
  obtain ⟨hEmb, hMap⟩ := original_chart_subtype_transport A w j
  change MeasurableEmbedding (fun z : e.target ↦ e.symm z) at hEmb
  change ν.map (fun z : e.target ↦ e.symm z) = _ at hMap
  rw [← hMap, hEmb.lintegral_map, ← hCoe,
    (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).lintegral_map]

/-- The original area in the product-plane coordinates used by the weak tests. -/
theorem normal_area_plane_lintegral (j : ℕ) (P : M → ℝ≥0∞) :
    let e := A.chart j
    let L := Complex.equivRealProdCLM.symm
    (∫⁻ p in e.source, P p ∂areaMeasure w) =
      ∫⁻ q in L ⁻¹' e.target, ENNReal.ofReal (w.weight j (L q)) * P (e.symm (L q)) := by
  intro e L
  rw [normal_area_chart_lintegral A w j P]
  have hW : AEMeasurable (fun z ↦ ENNReal.ofReal (w.weight j z))
      (volume.restrict e.target) :=
    ((w.continuous j).aemeasurable e.open_target.measurableSet).ennreal_ofReal
  rw [coordinateArea, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume hW
    (fun z ↦ P (e.symm z)) e.open_target.measurableSet
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact (Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding
    (fun z ↦ ENNReal.ofReal (w.weight j z) * P (e.symm z)) e.target).symm

end WP.V5.Spectral.NormalWeakH1

end

section

set_option autoImplicit false
open Function Set Filter
open scoped Manifold ContDiff Topology

namespace WP.V5.Spectral.NormalWeakH1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
variable [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- A finite smooth partition subordinate to the original countable open cover. -/
theorem exists_finite_real_smooth_chart_partition [CompactSpace M]
    (U : ℕ → Set M) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ p, ∃ i, p ∈ U i) :
    ∃ s : Finset ℕ, ∃ ρ : ℕ → C^∞⟮𝓘(ℝ, ℂ), M; 𝓘(ℝ), ℝ⟯,
      (∀ i, tsupport (ρ i) ⊆ U i) ∧ (∀ i p, 0 ≤ ρ i p) ∧
      ∀ p, ∑ i ∈ s, ρ i p = 1 := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M := isManifold_real_of_complex_analytic
  obtain ⟨ρ, hρU⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ)
    isClosed_univ U hU (fun p _ ↦ mem_iUnion.mpr (hcover p))
  let hf := ρ.locallyFinite.finite_nonempty_of_compact
  refine ⟨hf.toFinset, ρ, hρU, ρ.nonneg, fun p ↦ ?_⟩
  have hSupport : support (fun i ↦ ρ i p) ⊆ (hf.toFinset : Set ℕ) := by
    intro i hi
    exact hf.mem_toFinset.mpr ⟨p, hi⟩
  rw [← finsum_eq_sum_of_support_subset _ hSupport]
  exact ρ.sum_eq_one (mem_univ p)

/-- Extend a real coordinate function by zero outside the source. -/
def extendRealFromChart (e : OpenPartialHomeomorph M ℂ) (u : ℂ → ℝ) : M → ℝ := by
  classical
  exact fun p ↦ if p ∈ e.source then u (e p) else 0

/-- Read a real carrier function in the chart and extend by zero. -/
def restrictRealToChart (e : OpenPartialHomeomorph M ℂ) (ρ : M → ℝ) : ℂ → ℝ := by
  classical
  exact fun z ↦ if z ∈ e.target then ρ (e.symm z) else 0

/-- A smooth coordinate function supported compactly inside an actual chart
extends by zero to a smooth function on the original carrier. -/
theorem contMDiff_extension_from_actual_chart
    {e : OpenPartialHomeomorph M ℂ} (he : e ∈ atlas ℂ M)
    {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hs : tsupport u ⊆ e.target) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (extendRealFromChart e u) := by
  classical
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M := isManifold_real_of_complex_analytic
  let K := e.symm '' tsupport u
  have hK : IsCompact K := huc.image_of_continuousOn (e.continuousOn_symm.mono hs)
  have hKsrc : K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hs hz)
  have he₀ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
  intro p
  by_cases hp : p ∈ e.source
  · have hUD : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ u := hu.contMDiff
    have hUAt : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ u (e p) := hUD.contMDiffAt
    apply (hUAt.comp p ((he₀ p hp).contMDiffAt (e.open_source.mem_nhds hp))).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    simp [extendRealFromChart, hq]
  · have hp' : p ∉ K := fun h ↦ hp (hKsrc h)
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hp'] with q hq
    unfold extendRealFromChart
    split_ifs with h
    · apply image_eq_zero_of_notMem_tsupport
      intro hsupp
      apply hq
      exact ⟨e q, hsupp, e.left_inv h⟩
    · rfl

omit [T2Space M] in
/-- The chart expression of an original smooth partition function is
zero-extendible in the same chart, with support compactly contained there. -/
theorem contDiff_actual_chart_cutoff
    {e : OpenPartialHomeomorph M ℂ} (he : e ∈ atlas ℂ M)
    {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ ρ)
    (hρc : HasCompactSupport ρ) (hρs : tsupport ρ ⊆ e.source) :
    let q := restrictRealToChart e ρ
    ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧ tsupport q ⊆ e.target := by
  classical
  intro q
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M := isManifold_real_of_complex_analytic
  let K := e '' tsupport ρ
  have hK : IsCompact K := hρc.image_of_continuousOn (e.continuousOn.mono hρs)
  have hKt : K ⊆ e.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact e.map_source (hρs hp)
  have hqK : support q ⊆ K := by
    intro z hz
    by_cases hzt : z ∈ e.target
    · have hs : e.symm z ∈ tsupport ρ :=
        subset_tsupport ρ
          (by simpa only [mem_support, q, restrictRealToChart, ite_eq_left hzt] using hz)
      exact ⟨e.symm z, hs, e.right_inv hzt⟩
    · exact False.elim (hz (by simp [q, restrictRealToChart, hzt]))
  have hqts : tsupport q ⊆ K := closure_minimal hqK hK.isClosed
  refine ⟨?_, hK.of_isClosed_subset (isClosed_tsupport q) hqts, hqts.trans hKt⟩
  have hInv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
  have hDiff : ContDiffOn ℝ ∞ (ρ ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (hρ.comp_contMDiffOn hInv)
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hzt : z ∈ e.target
  · apply ((hDiff z hzt).contDiffAt (e.open_target.mem_nhds hzt)).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hzt] with y hy
    simp [q, restrictRealToChart, hy]
  · have hzK : z ∉ K := fun h ↦ hzt (hKt h)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hqts h))

end WP.V5.Spectral.NormalWeakH1

end
