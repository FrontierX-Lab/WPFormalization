import Papers.WP.Proof.Geometry.ProjectiveMarkedCotangent
import Papers.WP.Proof.Geometry.HyperplaneCoordinates

noncomputable section
namespace WP.Geometry.ProjectiveNodal
open Matrix OnePoint Set Topology
open OnePointMobiusTopology
open scoped Manifold ContDiff

def patchMovingPoint (i : Fin 3) (p : StablePatch) : PLine :=
  boundaryPointHomeomorph i (firstProjective p.val)

theorem patchMovingPoint_commonEmbedding (i : Fin 3) (z : CommonSmooth) :
    patchMovingPoint i (commonEmbedding i z) = z.2 :=
  congrArg Prod.snd ((normalizedSmoothHomeomorph i).apply_symm_apply z)

/-- The actual normalized moving-point projection, descended through the original gluing. -/
def fourPointMovingPoint : FourPointTotal → PLine :=
  CommonOpenGluing.descend commonEmbedding commonEmbedding_isOpenEmbedding patchMovingPoint
    (fun i j z => (patchMovingPoint_commonEmbedding i z).trans
      (patchMovingPoint_commonEmbedding j z).symm)

theorem fourPointMovingPoint_include (i : Fin 3) (p : StablePatch) :
    fourPointMovingPoint (includePatch i p) = patchMovingPoint i p := rfl

theorem fourPointMovingPoint_common (z : CommonSmooth) :
    fourPointMovingPoint (commonSmoothGlobal z) = z.2 :=
  patchMovingPoint_commonEmbedding 0 z

theorem patchMovingPoint_analytic (i : Fin 3) :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω (patchMovingPoint i) :=
  (boundaryPointHomeomorph_analytic i).comp
    (firstProjective_analytic.comp stablePatch_val_analytic)

theorem fourPointMovingPoint_analytic :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω fourPointMovingPoint :=
  contMDiff_of_includePatch fourPointMovingPoint patchMovingPoint_analytic

def markedMovingPoint : Fin 4 → PLine → PLine :=
  ![fun _ => ∞, fun _ => (0 : ℂ), fun _ => (1 : ℂ), id]

theorem fourPointMovingPoint_section (a : Fin 4) (b : PLine) :
    fourPointMovingPoint (fourPointSection a b) = markedMovingPoint a b := by
  obtain ⟨i,u,rfl⟩ := basePatch_cover b
  rw [fourPointSection_basePatch, fourPointMovingPoint_include]
  fin_cases i <;> fin_cases a
  all_goals simp [patchMovingPoint, patchMark, boundaryRelabel, firstProjective,
    sectionMap, mark, boundaryPointHomeomorph, markedMovingPoint, basePatch,
    Equiv.swap_apply_def, reciprocalHomeomorph]
  · exact reciprocal_zero
  · exact reciprocal_infty
  · change reciprocal ((1 : ℂ) : PLine) = ((1 : ℂ) : PLine)
    rw [reciprocal_coe 1 (by norm_num)]
    simp

theorem fourPointMovingPoint_chart_inverse (i k : Fin 3) (z : ℂ × ℂ)
    (hz : z ∈ (fixedGlobalChart i k).target) :
    fourPointMovingPoint ((fixedGlobalChart i k).symm z) =
      boundaryPointHomeomorph i (firstProjective (parametrization k z)) := by
  change boundaryPointHomeomorph i (firstProjective ((fixedStableChart k).symm z).val) = _
  have he := (totalChart k).subtypeRestr_symm_apply
    (U := stablePatchOpen) ⟨centralPatch node⟩ hz.1
  change ((fixedStableChart k).symm z).val = parametrization k z at he
  rw [he]

def markedMovingScalar (a : Fin 4) (p : FourPointTotal) : ℂ :=
  lineCoordinates (if a = 0 then true else false) (fourPointMovingPoint p)

theorem markedMovingScalar_analyticAt (a : Fin 4) (p : FourPointTotal)
    (hp : fourPointMovingPoint p ∈ (lineChart (if a = 0 then true else false)).source) :
    ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω (markedMovingScalar a) p := by
  have hc := (contMDiffAt_of_mem_maximalAtlas
    (lineChart_mem_maximalAtlas (if a = 0 then true else false)) hp).comp p
      (fourPointMovingPoint_analytic p)
  apply hc.congr_of_eventuallyEq
  filter_upwards [fourPointMovingPoint_analytic.continuous.continuousAt.preimage_mem_nhds
    ((lineChart (if a = 0 then true else false)).open_source.mem_nhds hp)] with q hq
  exact (lineChart_eq_coordinates _ _ hq).symm

theorem markedMovingScalar_analyticAt_smooth_section (a : Fin 4) (u : SmoothBase) :
    ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω (markedMovingScalar a)
      (fourPointSection a (u.val : PLine)) := by
  apply markedMovingScalar_analyticAt
  rw [fourPointMovingPoint_section]
  fin_cases a
  · change (∞ : PLine) ∈ (lineChart true).source
    rw [lineChart_source]
    exact ⟨0, by simp [pointPatch]⟩
  · exact ProjectiveLineBundle.finite_mem_chart 0
  · exact ProjectiveLineBundle.finite_mem_chart 1
  · exact ProjectiveLineBundle.finite_mem_chart u.val

/-- Distinct base patches only intersect over the original smooth cross-ratio domain. -/
theorem basePatch_overlap_smooth (i j : Fin 3) (hij : i ≠ j) (b : PLine)
    (hi : b ∈ range (basePatch i)) (hj : b ∈ range (basePatch j)) :
    ∃ u : SmoothBase, (u.val : PLine) = b := by
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hj
  have hs := patchMarks_compatible i j u v (hu.trans hv.symm) 0
  rcases (includePatch_eq_iff i j _ _).mp hs with h | ⟨z,hz,_⟩
  · exact (hij h.1).elim
  refine ⟨z.1, ?_⟩
  calc
    (z.1.val : PLine) = patchBase i (commonEmbedding i z) := (patchBase_commonEmbedding i z).symm
    _ = patchBase i (patchMark i u.val u.property 0) := congrArg (patchBase i) hz
    _ = b := hu

theorem boundaryBaseHomeomorph_involutive (i : Fin 3) :
    Function.Involutive (boundaryBaseHomeomorph i) := by
  fin_cases i
  · exact fun _ => rfl
  · exact reflectSmoothBase.left_inv
  · exact inverseSmoothBase.left_inv

theorem smooth_basePatch_preimage (i : Fin 3) (u : SmoothBase) :
    basePatch i ⟨(boundaryBaseHomeomorph i u).val, (boundaryBaseHomeomorph i u).property.2⟩ =
      (u.val : PLine) := by
  change boundaryPointHomeomorph i ((boundaryBaseHomeomorph i u).val : PLine) = _
  rw [← boundaryBaseHomeomorph_coe, boundaryBaseHomeomorph_involutive]

theorem smooth_mem_all_basePatches (i : Fin 3) (u : SmoothBase) :
    (u.val : PLine) ∈ range (basePatch i) :=
  ⟨_, smooth_basePatch_preimage i u⟩

theorem baseScalarChart_smooth (i : Fin 3) (u : SmoothBase) :
    baseScalarChart i (u.val : PLine) = (boundaryBaseHomeomorph i u).val := by
  rw [← smooth_basePatch_preimage i u, baseScalarChart_basePatch]

theorem baseScalarChart_smooth_ne_zero (i : Fin 3) (u : SmoothBase) :
    baseScalarChart i (u.val : PLine) ≠ 0 := by
  rw [baseScalarChart_smooth]
  exact (boundaryBaseHomeomorph i u).property.1

theorem baseScalarChart_smooth_ne_one (i : Fin 3) (u : SmoothBase) :
    baseScalarChart i (u.val : PLine) ≠ 1 := by
  rw [baseScalarChart_smooth]
  exact (boundaryBaseHomeomorph i u).property.2

end WP.Geometry.ProjectiveNodal
