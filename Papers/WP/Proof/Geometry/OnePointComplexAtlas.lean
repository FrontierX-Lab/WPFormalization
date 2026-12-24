import Papers.WP.Proof.Geometry.ProjectiveFourPointLocalModels
import Papers.WP.Proof.Geometry.ProjectiveNodalHolomorphic

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open OnePoint Set Topology IsManifold Filter
open OnePointMobiusTopology
open scoped Manifold ContDiff Topology

theorem pointPatch_range_finite : range (pointPatch false) = {x : PLine | x ≠ (∞ : PLine)} := by
  ext x
  exact (OnePoint.ne_infty_iff_exists).symm

theorem pointPatch_range_inverse : range (pointPatch true) = {x : PLine | x ≠ ((0 : ℂ) : PLine)} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact reciprocal_coe_ne_zero z
  · intro hx
    have hi : reciprocal x ≠ (∞ : PLine) := fun h => hx ((reciprocal_eq_infty_iff x).mp h)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hi
    exact ⟨z, by change reciprocal (z : PLine) = x; rw [hz, reciprocal_involutive]⟩

def lineCoordinates (i : Bool) (x : PLine) : ℂ :=
  if i then finiteValue (reciprocal x) else finiteValue x

theorem lineCoordinates_pointPatch (i : Bool) (z : ℂ) :
    lineCoordinates i (pointPatch i z) = z := by
  cases i
  · rfl
  · change finiteValue (reciprocal (reciprocal (z : PLine))) = z
    rw [reciprocal_involutive, finiteValue_coe]

def lineChart (i : Bool) : OpenPartialHomeomorph PLine ℂ :=
  ((pointPatch_isOpenEmbedding i).toOpenPartialHomeomorph (pointPatch i)).symm

@[simp] theorem lineChart_source (i : Bool) : (lineChart i).source = range (pointPatch i) := by
  simp [lineChart]

@[simp] theorem lineChart_target (i : Bool) : (lineChart i).target = univ := rfl
@[simp] theorem lineChart_symm_apply (i : Bool) (z : ℂ) : (lineChart i).symm z = pointPatch i z := rfl
@[simp] theorem lineChart_symm_coe (i : Bool) : ⇑(lineChart i).symm = pointPatch i := rfl

@[simp] theorem lineChart_pointPatch (i : Bool) (z : ℂ) : lineChart i (pointPatch i z) = z :=
  (pointPatch_isOpenEmbedding i).toOpenPartialHomeomorph_left_inv (pointPatch i)

theorem lineChart_eq_coordinates (i : Bool) (x : PLine) (hx : x ∈ (lineChart i).source) :
    lineChart i x = lineCoordinates i x := by
  calc
    lineChart i x = lineCoordinates i (pointPatch i (lineChart i x)) :=
      (lineCoordinates_pointPatch i _).symm
    _ = lineCoordinates i x := congrArg (lineCoordinates i) ((lineChart i).left_inv hx)

def lineOverlap (i j : Bool) : Set ℂ := if i = j then univ else {z | z ≠ 0}
def lineTransition (i j : Bool) (z : ℂ) : ℂ := if i = j then z else z⁻¹

theorem lineChart_transition_source (i j : Bool) :
    ((lineChart i).symm.trans (lineChart j)).source = lineOverlap i j := by
  have he : ((lineChart i).symm.trans (lineChart j)).source =
      pointPatch i ⁻¹' range (pointPatch j) := by simp
  rw [he]
  cases i <;> cases j <;>
    ext z <;> simp [pointPatch_range_finite, pointPatch_range_inverse, lineOverlap,
      pointPatch, reciprocal_eq_infty_iff, reciprocal_coe_ne_zero]

theorem lineChart_transition_formula (i j : Bool) (z : ℂ) (hz : z ∈ lineOverlap i j) :
    ((lineChart i).symm.trans (lineChart j)) z = lineTransition i j z := by
  have hs : z ∈ ((lineChart i).symm.trans (lineChart j)).source := by
    rwa [lineChart_transition_source]
  have hm : pointPatch i z ∈ (lineChart j).source := hs.2
  change lineChart j (pointPatch i z) = _
  rw [lineChart_eq_coordinates j (pointPatch i z) hm]
  cases i <;> cases j <;>
    simp [lineCoordinates, pointPatch, lineTransition]

theorem lineTransition_analytic (i j : Bool) : ContDiffOn ℂ ω (lineTransition i j) (lineOverlap i j) := by
  cases i <;> cases j
  · exact contDiff_id.contDiffOn
  · exact contDiff_id.contDiffOn.inv fun _ h => h
  · exact contDiff_id.contDiffOn.inv fun _ h => h
  · exact contDiff_id.contDiffOn

theorem lineChart_transition_analytic (i j : Bool) :
    ContDiffOn ℂ ω ((lineChart i).symm.trans (lineChart j))
      ((lineChart i).symm.trans (lineChart j)).source := by
  rw [lineChart_transition_source]
  exact (lineTransition_analytic i j).congr (fun z hz => lineChart_transition_formula i j z hz)

theorem exists_lineChart (x : PLine) : ∃ i : Bool, x ∈ (lineChart i).source := by
  obtain ⟨i, z, rfl⟩ := pointPatch_cover x
  exact ⟨i, by rw [lineChart_source]; exact ⟨z, rfl⟩⟩

/-- The ordinary two-chart complex atlas on the original compactified complex line topology. -/
instance lineChartedSpace : ChartedSpace ℂ PLine where
  atlas := range lineChart
  chartAt x := lineChart (Classical.choose (exists_lineChart x))
  mem_chart_source x := Classical.choose_spec (exists_lineChart x)
  chart_mem_atlas _ := ⟨_, rfl⟩

instance lineComplexAnalytic : IsManifold 𝓘(ℂ) ω PLine := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ] using lineChart_transition_analytic i j

theorem lineChart_mem_maximalAtlas (i : Bool) : lineChart i ∈ maximalAtlas 𝓘(ℂ) ω PLine :=
  StructureGroupoid.subset_maximalAtlas _ ⟨i, rfl⟩

theorem pointPatch_analytic (i : Bool) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (pointPatch i) := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas (lineChart_mem_maximalAtlas i)
  rw [lineChart_target, contMDiffOn_univ] at h
  exact h

theorem coe_complex_analytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (OnePoint.some : ℂ → PLine) :=
  pointPatch_analytic false

theorem contMDiff_of_pointPatch {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] (f : PLine → M)
    (hf : ∀ i : Bool, ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) ω (f ∘ pointPatch i)) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) ω f := by
  intro p
  obtain ⟨i, hi⟩ := exists_lineChart p
  have hc := contMDiffAt_of_mem_maximalAtlas (lineChart_mem_maximalAtlas i) hi
  have hg := (hf i (lineChart i p)).comp p hc
  apply hg.congr_of_eventuallyEq
  filter_upwards [(lineChart i).open_source.mem_nhds hi] with q hq
  exact congrArg f ((lineChart i).left_inv hq).symm

theorem reciprocal_pointPatch (i : Bool) (z : ℂ) :
    reciprocal (pointPatch i z) = pointPatch (!i) z := by
  cases i
  · rfl
  · exact reciprocal_involutive (z : PLine)

theorem reciprocal_complex_analytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (reciprocal : PLine → PLine) := by
  apply contMDiff_of_pointPatch (E := ℂ) reciprocal
  intro i
  have he : reciprocal ∘ pointPatch i = pointPatch (!i) := funext (reciprocal_pointPatch i)
  rw [he]
  exact pointPatch_analytic (!i)

theorem reflectLine_inverse_chart (z : ℂ) (hz : z ≠ 1) :
    reflectLine (pointPatch true z) = pointPatch true (z / (z-1)) := by
  by_cases h0 : z = 0
  · subst z
    change reflectLine (reciprocal ((0 : ℂ) : PLine)) = reciprocal (((0 / (0-1) : ℂ)) : PLine)
    simp
  · have hd : z-1 ≠ 0 := sub_ne_zero.mpr hz
    have hq : z/(z-1) ≠ 0 := div_ne_zero h0 hd
    change reflectLine (reciprocal (z : PLine)) = reciprocal ((z/(z-1) : ℂ) : PLine)
    rw [reciprocal_coe z h0, reflectLine_coe, reciprocal_coe _ hq]
    apply congrArg (OnePoint.some : ℂ → PLine)
    field_simp

theorem reflectLine_pointPatch_analytic (i : Bool) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (reflectLine ∘ pointPatch i) := by
  cases i
  · change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℂ => ((1-z : ℂ) : PLine))
    exact coe_complex_analytic.comp (contDiff_const.sub contDiff_id).contMDiff
  · intro z
    by_cases hz : z = 0
    · subst z
      have hd : ContDiffAt ℂ ω (fun z : ℂ => z/(z-1)) 0 :=
        contDiffAt_id.div (contDiffAt_id.sub contDiffAt_const) (by norm_num)
      have hc := (pointPatch_analytic true _).comp 0 hd.contMDiffAt
      apply hc.congr_of_eventuallyEq
      have hn : ∀ᶠ w : ℂ in 𝓝 0, w ≠ 1 := isOpen_ne.mem_nhds (by norm_num)
      filter_upwards [hn] with w hw
      exact reflectLine_inverse_chart w hw
    · have hd : ContDiffAt ℂ ω (fun w : ℂ => 1-w⁻¹) z :=
        contDiffAt_const.sub (contDiffAt_id.inv hz)
      have hc := (coe_complex_analytic _).comp z hd.contMDiffAt
      apply hc.congr_of_eventuallyEq
      have hn : ∀ᶠ w : ℂ in 𝓝 z, w ≠ 0 := isOpen_ne.mem_nhds hz
      filter_upwards [hn] with w hw
      change reflectLine (reciprocal (w : PLine)) = ((1-w⁻¹ : ℂ) : PLine)
      rw [reciprocal_coe w hw, reflectLine_coe]

theorem reflectLine_complex_analytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω reflectLine :=
  contMDiff_of_pointPatch reflectLine reflectLine_pointPatch_analytic

theorem reflectLine_symm_eq : reflectLine.symm = reflectLine := by
  apply Homeomorph.ext
  intro x
  cases x using OnePoint.rec <;> rfl

theorem boundaryPointHomeomorph_analytic (i : Fin 3) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (boundaryPointHomeomorph i) := by
  fin_cases i
  · exact contMDiff_id
  · exact reflectLine_complex_analytic
  · exact reciprocal_complex_analytic

theorem boundaryPointHomeomorph_symm_analytic (i : Fin 3) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (boundaryPointHomeomorph i).symm := by
  fin_cases i
  · exact contMDiff_id
  · change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω reflectLine.symm
    rw [reflectLine_symm_eq]
    exact reflectLine_complex_analytic
  · exact reciprocal_complex_analytic

end WP.Geometry.ProjectiveNodal
