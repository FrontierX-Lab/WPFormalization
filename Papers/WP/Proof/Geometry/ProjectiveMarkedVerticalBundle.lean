import Papers.WP.Proof.Geometry.FourPointMarkedDifferential
import Papers.WP.Proof.Geometry.AnalyticTangentMap

noncomputable section
namespace WP.Geometry.ProjectiveNodal
open Bundle Set Topology
open WP.Geometry.AnalyticTangent
open scoped Manifold ContDiff

/-- Actual relative tangent kernel restricted to the four marked sections. -/
abbrev MarkedVerticalTangent (a : Fin 4) (b : PLine) : Type :=
  (fourPointParameterDifferential (fourPointSection a b)).ker

abbrev MarkedVerticalTotal (a : Fin 4) := TotalSpace ℂ (MarkedVerticalTangent a)

def markedVerticalInclusion (a : Fin 4) (p : MarkedVerticalTotal a) :
    TotalSpace (ℂ × ℂ) (MarkedAmbientTangent a) := ⟨p.proj,p.snd.val⟩

instance markedVerticalTopologicalSpace (a : Fin 4) : TopologicalSpace (MarkedVerticalTotal a) :=
  TopologicalSpace.induced (markedVerticalInclusion a) inferInstance

theorem markedVerticalInclusion_isInducing (a : Fin 4) : IsInducing (markedVerticalInclusion a) := ⟨rfl⟩

theorem markedVerticalInclusion_isEmbedding (a : Fin 4) : IsEmbedding (markedVerticalInclusion a) := by
  refine ⟨markedVerticalInclusion_isInducing a, ?_⟩
  rintro ⟨b,v⟩ ⟨c,w⟩ h
  have hbc : b = c := congrArg TotalSpace.proj h
  subst c
  have hvw : v.val = w.val := by
    exact congrArg (fun p : TotalSpace (ℂ × ℂ) (MarkedAmbientTangent a) =>
      (show ℂ × ℂ from p.snd)) h
  have he : v = w := Subtype.ext hvw
  subst w
  rfl

/-- The literal kernel locus in the original marked ambient tangent pullback. -/
abbrev MarkedVerticalLocus (a : Fin 4) :=
  {p : TotalSpace (ℂ × ℂ) (MarkedAmbientTangent a) //
    fourPointParameterDifferential (fourPointSection a p.proj) p.snd = 0}

def markedVerticalLocusHomeomorph (a : Fin 4) : MarkedVerticalTotal a ≃ₜ MarkedVerticalLocus a where
  toFun p := ⟨markedVerticalInclusion a p,p.snd.property⟩
  invFun p := ⟨p.val.proj,⟨p.val.snd,p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (markedVerticalInclusion_isInducing a).continuous.subtype_mk _
  continuous_invFun := (markedVerticalInclusion_isInducing a).continuous_iff.mpr continuous_subtype_val

theorem markedVerticalInclusion_continuous (a : Fin 4) : Continuous (markedVerticalInclusion a) :=
  (markedVerticalInclusion_isInducing a).continuous

theorem markedVertical_proj_continuous (a : Fin 4) :
    Continuous (TotalSpace.proj : MarkedVerticalTotal a → PLine) :=
  (Pullback.continuous_proj (ℂ × ℂ) _ (fourPointSectionMap a)).comp
    (markedVerticalInclusion_continuous a)

theorem markedVertical_totalMk_isInducing (a : Fin 4) (b : PLine) :
    IsInducing (@TotalSpace.mk _ ℂ (MarkedVerticalTangent a) b) := by
  apply (markedVerticalInclusion_isInducing a).of_comp_iff.mp
  exact (FiberBundle.totalSpaceMk_isInducing (ℂ × ℂ) (MarkedAmbientTangent a) b).comp
    IsInducing.subtypeVal

def markedAmbientChartCoordinate (a : Fin 4) (i : Fin 3)
    (p : TotalSpace (ℂ × ℂ) (MarkedAmbientTangent a)) : ℂ :=
  markedModelCoordinate (boundaryRelabel i a)
    (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ)
      (fixedGlobalChart i (markChartIndex (boundaryRelabel i a))) (fourPointSection a p.proj) p.snd)

theorem markedAmbientChartCoordinate_continuousOn (a : Fin 4) (i : Fin 3) :
    ContinuousOn (markedAmbientChartCoordinate a i)
      {p | p.proj ∈ range (basePatch i)} := by
  let e := fixedGlobalChart i (markChartIndex (boundaryRelabel i a))
  have ht := (tangentMap_analyticOn (fixedGlobalChart_analyticOn i (markChartIndex (boundaryRelabel i a)))
    e.open_source).continuousOn
  have hc : ContinuousOn
      (fun p : TotalSpace (ℂ × ℂ) (MarkedAmbientTangent a) =>
        tangentMap 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) e (Bundle.Pullback.lift (fourPointSectionMap a) p))
      {p | p.proj ∈ range (basePatch i)} :=
    ht.comp (Pullback.continuous_lift (ℂ × ℂ) _ (fourPointSectionMap a)).continuousOn
      (fun p hp => marked_global_chart_source_of_base a i p.proj hp)
  exact (markedModelCoordinate (boundaryRelabel i a)).continuous.comp_continuousOn
    (modelTangentSnd_analytic.continuous.comp_continuousOn hc)

def markedVerticalChartCoordinate (a : Fin 4) (i : Fin 3) (p : MarkedVerticalTotal a) : ℂ :=
  markedAmbientChartCoordinate a i (markedVerticalInclusion a p)

theorem markedVerticalChartCoordinate_continuousOn (a : Fin 4) (i : Fin 3) :
    ContinuousOn (markedVerticalChartCoordinate a i) {p | p.proj ∈ range (basePatch i)} :=
  (markedAmbientChartCoordinate_continuousOn a i).comp
    (markedVerticalInclusion_continuous a).continuousOn (fun _ h => h)

theorem markedVerticalChartCoordinate_eq (a : Fin 4) (i : Fin 3) (p : MarkedVerticalTotal a)
    (hp : p.proj ∈ range (basePatch i)) :
    markedVerticalChartCoordinate a i p = markedVerticalCoordinateAt a i p.proj hp p.snd :=
  (markedVerticalCoordinateAt_apply a i p.proj hp p.snd).symm


theorem markedModelFrame_analytic (a : Fin 4) :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, ℂ × ℂ) ω
      (fun p : ℂ × ℂ => markedModelFrame a p.1 p.2) := by
  fin_cases a
  · change ContMDiff _ _ _ (fun p : ℂ × ℂ => (0,p.2))
    exact contMDiff_const.prodMk_space contMDiff_snd
  · change ContMDiff _ _ _ (fun p : ℂ × ℂ => (0,p.2))
    exact contMDiff_const.prodMk_space contMDiff_snd
  · change ContMDiff _ _ _ (fun p : ℂ × ℂ => (p.2,-p.1*p.2))
    exact contMDiff_snd.prodMk_space (contMDiff_fst.neg.mul contMDiff_snd)
  · change ContMDiff _ _ _ (fun p : ℂ × ℂ => (-p.1*p.2,p.2))
    exact (contMDiff_fst.neg.mul contMDiff_snd).prodMk_space contMDiff_snd

def markedTangentFrame (a : Fin 4) (i : Fin 3) (p : PLine × ℂ) :
    TangentBundle 𝓘(ℂ, ℂ × ℂ) FourPointTotal :=
  tangentMap 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ)
    (fixedGlobalChart i (markChartIndex (boundaryRelabel i a))).symm
    ⟨fixedGlobalChart i (markChartIndex (boundaryRelabel i a)) (fourPointSection a p.1),
      markedModelFrame (boundaryRelabel i a) (baseScalarChart i p.1) p.2⟩

theorem markedTangentFrame_proj (a : Fin 4) (i : Fin 3) (p : PLine × ℂ)
    (hp : p.1 ∈ range (basePatch i)) :
    (markedTangentFrame a i p).proj = fourPointSection a p.1 :=
  (fixedGlobalChart i (markChartIndex (boundaryRelabel i a))).left_inv
    (marked_global_chart_source_of_base a i p.1 hp)

theorem markedTangentFrame_analyticOn (a : Fin 4) (i : Fin 3) :
    ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ, ℂ × ℂ)).tangent ω
      (markedTangentFrame a i) {p | p.1 ∈ range (basePatch i)} := by
  let e := fixedGlobalChart i (markChartIndex (boundaryRelabel i a))
  have hc : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, ℂ × ℂ) ω
      (fun p : PLine × ℂ => e (fourPointSection a p.1)) {p | p.1 ∈ range (basePatch i)} :=
    (fixedGlobalChart_analyticOn i (markChartIndex (boundaryRelabel i a))).comp
      ((fourPointSection_analytic a).comp contMDiff_fst).contMDiffOn
      (fun p hp => marked_global_chart_source_of_base a i p.1 hp)
  have hb : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω
      (fun p : PLine × ℂ => baseScalarChart i p.1) {p | p.1 ∈ range (basePatch i)} :=
    (baseScalarChart_analyticOn i).comp contMDiff_fst.contMDiffOn
      (fun _ hp => (baseScalarChart_source i).symm ▸ hp)
  have hf := (markedModelFrame_analytic (boundaryRelabel i a)).comp_contMDiffOn
    (hb.prodMk contMDiffOn_snd)
  have ht := modelTangentMk_analytic.comp_contMDiffOn (hc.prodMk hf)
  exact (tangentMap_analyticOn (fixedGlobalChart_symm_analyticOn i
    (markChartIndex (boundaryRelabel i a))) e.open_target).comp ht
      (fun p hp => e.map_source (marked_global_chart_source_of_base a i p.1 hp))

def markedVerticalChartInverse (a : Fin 4) (i : Fin 3) (p : PLine × ℂ) : MarkedVerticalTotal a := by
  classical
  exact ⟨p.1, if h : p.1 ∈ range (basePatch i) then (markedVerticalCoordinateAt a i p.1 h).symm p.2 else 0⟩

theorem markedVerticalChartInverse_proj (a : Fin 4) (i : Fin 3) (p : PLine × ℂ) :
    (markedVerticalChartInverse a i p).proj = p.1 := rfl

theorem markedVerticalChartInverse_lift (a : Fin 4) (i : Fin 3) (p : PLine × ℂ)
    (hp : p.1 ∈ range (basePatch i)) :
    Pullback.lift (fourPointSectionMap a)
      (markedVerticalInclusion a (markedVerticalChartInverse a i p)) = markedTangentFrame a i p := by
  classical
  apply TotalSpace.ext
  · exact (markedTangentFrame_proj a i p hp).symm
  · apply heq_of_eq
    change (if h : p.1 ∈ range (basePatch i) then
      (markedVerticalCoordinateAt a i p.1 h).symm p.2 else 0).val = _
    rw [dite_eq_left hp]
    exact markedVerticalCoordinateAt_symm_val a i p.1 hp p.2

theorem markedVerticalChartInverse_continuousOn (a : Fin 4) (i : Fin 3) :
    ContinuousOn (markedVerticalChartInverse a i) {p | p.1 ∈ range (basePatch i)} := by
  apply (markedVerticalInclusion_isInducing a).continuousOn_iff.mpr
  apply (inducing_pullbackTotalSpaceEmbedding (ℂ × ℂ) _ (fourPointSectionMap a)).continuousOn_iff.mpr
  apply (continuousOn_fst.prodMk (markedTangentFrame_analyticOn a i).continuousOn).congr
  intro p hp
  exact Prod.ext rfl (markedVerticalChartInverse_lift a i p hp)


def markedVerticalChartForward (a : Fin 4) (i : Fin 3) (p : MarkedVerticalTotal a) : PLine × ℂ :=
  (p.proj, markedVerticalChartCoordinate a i p)

theorem markedVerticalChartInverse_forward (a : Fin 4) (i : Fin 3) (p : MarkedVerticalTotal a)
    (hp : p.proj ∈ range (basePatch i)) :
    markedVerticalChartInverse a i (markedVerticalChartForward a i p) = p := by
  classical
  rcases p with ⟨b,v⟩
  change (⟨b,if h : b ∈ range (basePatch i) then
    (markedVerticalCoordinateAt a i b h).symm (markedVerticalChartCoordinate a i ⟨b,v⟩)
    else 0⟩ : MarkedVerticalTotal a) = ⟨b,v⟩
  rw [dite_eq_left hp, markedVerticalChartCoordinate_eq a i ⟨b,v⟩ hp,
    (markedVerticalCoordinateAt a i b hp).symm_apply_apply]

theorem markedVerticalChartForward_inverse (a : Fin 4) (i : Fin 3) (p : PLine × ℂ)
    (hp : p.1 ∈ range (basePatch i)) :
    markedVerticalChartForward a i (markedVerticalChartInverse a i p) = p := by
  classical
  apply Prod.ext
  · rfl
  rw [show (markedVerticalChartForward a i (markedVerticalChartInverse a i p)).2 =
      markedVerticalChartCoordinate a i (markedVerticalChartInverse a i p) from rfl,
    markedVerticalChartCoordinate_eq a i (markedVerticalChartInverse a i p) hp]
  change markedVerticalCoordinateAt a i p.1 hp
    (if h : p.1 ∈ range (basePatch i) then (markedVerticalCoordinateAt a i p.1 h).symm p.2 else 0) = _
  rw [dite_eq_left hp, (markedVerticalCoordinateAt a i p.1 hp).apply_symm_apply]

def markedVerticalTrivialization (a : Fin 4) (i : Fin 3) :
    Trivialization ℂ (TotalSpace.proj : MarkedVerticalTotal a → PLine) where
  toFun := markedVerticalChartForward a i
  invFun := markedVerticalChartInverse a i
  source := {p | p.proj ∈ range (basePatch i)}
  target := range (basePatch i) ×ˢ univ
  map_source' _ hp := ⟨hp,mem_univ _⟩
  map_target' _ hp := hp.1
  left_inv' := markedVerticalChartInverse_forward a i
  right_inv' p hp := markedVerticalChartForward_inverse a i p hp.1
  open_source := (basePatch_isOpenEmbedding i).isOpen_range.preimage (markedVertical_proj_continuous a)
  open_target := (basePatch_isOpenEmbedding i).isOpen_range.prod isOpen_univ
  continuousOn_toFun := (markedVertical_proj_continuous a).continuousOn.prodMk
    (markedVerticalChartCoordinate_continuousOn a i)
  continuousOn_invFun := (markedVerticalChartInverse_continuousOn a i).mono (fun _ h => h.1)
  baseSet := range (basePatch i)
  open_baseSet := (basePatch_isOpenEmbedding i).isOpen_range
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

instance markedVerticalTrivialization_linear (a : Fin 4) (i : Fin 3) :
    (markedVerticalTrivialization a i).IsLinear ℂ where
  linear b hb := by
    change IsLinearMap ℂ (fun v => markedVerticalChartCoordinate a i ⟨b,v⟩)
    have he : (fun v => markedVerticalChartCoordinate a i ⟨b,v⟩) = markedVerticalCoordinateAt a i b hb :=
      funext (fun v => markedVerticalChartCoordinate_eq a i ⟨b,v⟩ hb)
    rw [he]
    exact (markedVerticalCoordinateAt a i b hb).toLinearEquiv.toLinearMap.isLinear

def markedVerticalChartIndex (b : PLine) : Fin 3 := Classical.choose (basePatch_cover b)

theorem markedVerticalChartIndex_mem (b : PLine) :
    b ∈ range (basePatch (markedVerticalChartIndex b)) :=
  Classical.choose_spec (basePatch_cover b)

instance markedVertical_fiberBundle (a : Fin 4) : FiberBundle ℂ (MarkedVerticalTangent a) where
  totalSpaceMk_isInducing' := markedVertical_totalMk_isInducing a
  trivializationAtlas' := range (markedVerticalTrivialization a)
  trivializationAt' b := markedVerticalTrivialization a (markedVerticalChartIndex b)
  mem_baseSet_trivializationAt' := markedVerticalChartIndex_mem
  trivialization_mem_atlas' _ := ⟨_,rfl⟩


/-- The transition coefficient is computed using the actual derivative of the chart changes. -/
def markedKernelTransition (a : Fin 4) (i j : Fin 3) (b : PLine) : ℂ :=
  markedModelCoordinate (boundaryRelabel j a)
    (tangentMap 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ)
      (fixedGlobalChart j (markChartIndex (boundaryRelabel j a)))
      (markedTangentFrame a i (b,1))).snd

theorem markedKernelTransition_analyticOn (a : Fin 4) (i j : Fin 3) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (markedKernelTransition a i j)
      (range (basePatch i) ∩ range (basePatch j)) := by
  have hf : ContMDiffOn 𝓘(ℂ) (𝓘(ℂ, ℂ × ℂ)).tangent ω
      (fun b => markedTangentFrame a i (b,1)) (range (basePatch i) ∩ range (basePatch j)) :=
    (markedTangentFrame_analyticOn a i).comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun _ hb => hb.1)
  have ht := tangentMap_analyticOn (fixedGlobalChart_analyticOn j
    (markChartIndex (boundaryRelabel j a)))
    (fixedGlobalChart j (markChartIndex (boundaryRelabel j a))).open_source
  have hcomp := ht.comp hf (fun b hb => by
    change (markedTangentFrame a i (b,1)).proj ∈
      (fixedGlobalChart j (markChartIndex (boundaryRelabel j a))).source
    rw [markedTangentFrame_proj a i (b,1) hb.1]
    exact marked_global_chart_source_of_base a j b hb.2)
  exact (markedModelCoordinate (boundaryRelabel j a)).contMDiff.comp_contMDiffOn
    (modelTangentSnd_analytic.comp_contMDiffOn hcomp)

theorem markedKernelTransition_actual (a : Fin 4) (i j : Fin 3) (b : PLine)
    (hi : b ∈ range (basePatch i)) :
    markedKernelTransition a i j b =
      markedVerticalChartCoordinate a j (markedVerticalChartInverse a i (b,1)) := by
  unfold markedKernelTransition
  rw [← markedVerticalChartInverse_lift a i (b,1) hi]
  rfl

theorem markedVerticalTrivialization_coordChange (a : Fin 4) (i j : Fin 3) (b : PLine)
    (hb : b ∈ (markedVerticalTrivialization a i).baseSet ∩
      (markedVerticalTrivialization a j).baseSet) :
    (markedVerticalTrivialization a i).coordChangeL ℂ (markedVerticalTrivialization a j) b =
      markedKernelTransition a i j b • ContinuousLinearMap.id ℂ ℂ := by
  let L := (markedVerticalTrivialization a i).coordChangeL ℂ (markedVerticalTrivialization a j) b
  have h1 : L 1 = markedKernelTransition a i j b := by
    rw [Trivialization.coordChangeL_apply' _ _ hb]
    exact (markedKernelTransition_actual a i j b hb.1).symm
  apply ContinuousLinearMap.ext
  intro z
  change L z = markedKernelTransition a i j b * z
  have hz : L z = z • L 1 := by simpa using L.map_smul z (1 : ℂ)
  rw [hz,h1]
  exact mul_comm _ _

instance markedVertical_vectorBundle (a : Fin 4) : VectorBundle ℂ ℂ (MarkedVerticalTangent a) where
  trivialization_linear' := by
    intro e he
    have hem : e ∈ range (markedVerticalTrivialization a) := he.out
    obtain ⟨i,rfl⟩ := hem
    exact markedVerticalTrivialization_linear a i
  continuousOn_coordChange' := by
    intro e e' he he'
    have hem : e ∈ range (markedVerticalTrivialization a) := he.out
    have he'm : e' ∈ range (markedVerticalTrivialization a) := he'.out
    obtain ⟨i,rfl⟩ := hem
    obtain ⟨j,rfl⟩ := he'm
    apply (((markedKernelTransition_analyticOn a i j).continuousOn).smul
      (continuousOn_const : ContinuousOn (fun _ : PLine => ContinuousLinearMap.id ℂ ℂ) _)).congr
    intro b hb
    exact markedVerticalTrivialization_coordChange a i j b hb

instance markedVertical_analyticBundle (a : Fin 4) :
    ContMDiffVectorBundle ω ℂ (MarkedVerticalTangent a) 𝓘(ℂ) where
  contMDiffOn_coordChangeL := by
    intro e e' he he'
    have hem : e ∈ range (markedVerticalTrivialization a) := he.out
    have he'm : e' ∈ range (markedVerticalTrivialization a) := he'.out
    obtain ⟨i,rfl⟩ := hem
    obtain ⟨j,rfl⟩ := he'm
    apply ((markedKernelTransition_analyticOn a i j).smul
      (contMDiffOn_const : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
        (fun _ : PLine => ContinuousLinearMap.id ℂ ℂ) _)).congr
    intro b hb
    exact markedVerticalTrivialization_coordChange a i j b hb

end WP.Geometry.ProjectiveNodal
