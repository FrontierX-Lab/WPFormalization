import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideExactWeights
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.OrdinaryKernels

/-! The original forest law disintegrates over the literal patch and all
complete child shapes. On those shape fibres, its angular and root-mark
laws are the original product restrictions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open MeasureTheory Set Common Common.Followup VertexRoot CyclicReroot OrdinaryOffspring
open FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry
open scoped ENNReal

private theorem rootPatchQ_shape_sum :
    rootPatchQ = (biasedRootPatchMeasure univ)⁻¹ • Measure.sum (fun p : PatchShape =>
      (patchWeight p * ENNReal.ofReal (rootBias p)) • (patchCellMeasure p).map (Sigma.mk p)) := by
  unfold rootPatchQ
  congr 1
  unfold biasedRootPatchMeasure rootPatchMeasure
  rw [withDensity_sum]
  congr 1
  funext p
  let f (x : Coordinates p.shape) : RootBlobSeed := ⟨p,x⟩
  let g (d : RootBlobSeed) := ENNReal.ofReal (rootBias d.1)
  have hf : Measurable f := WP.V5.BC.measurable_sigma_inclusion p
  have hG : Measurable g := measurable_rootBias
  change ((patchWeight p • (patchCellMeasure p).map f).withDensity g) =
    (patchWeight p * ENNReal.ofReal (rootBias p)) • (patchCellMeasure p).map f
  rw [withDensity_smul_measure, WP.V5.BC.withDensity_map_pullback _ f hf g hG]
  change patchWeight p • ((patchCellMeasure p).withDensity
      (fun _ => ENNReal.ofReal (rootBias p))).map f = _
  rw [withDensity_const,Measure.map_smul _ hf.aemeasurable,smul_smul]

private theorem mapped_independent_bind {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) [SFinite ν] (f : A → C) (F : A × B → D)
    (hf : Measurable f) (hF : Measurable F) (K : C → Measure D) (hK : Measurable K)
    (h : ∀ a, K (f a) = ν.map (fun b => F (a,b))) :
    (μ.map f).bind K = (μ.prod ν).map F := by
  ext X hX
  rw [Measure.bind_apply hX hK.aemeasurable,Measure.map_apply hF hX]
  let k (c : C) := K c X
  have hk : Measurable k := (Measure.measurable_coe hX).comp hK
  change (∫⁻ c, k c ∂(μ.map f)) = _
  rw [lintegral_map hk hf,Measure.prod_apply (hF hX)]
  apply lintegral_congr
  intro a
  dsimp only [k]
  let G (b : B) := F (a,b)
  have hG : Measurable G := hF.comp (measurable_const.prodMk measurable_id)
  rw [h a]
  change (ν.map G) X = _
  rw [Measure.map_apply hG hX]
  rfl

private theorem markedPatch_shape_sum :
    rootDecorationQ = (biasedRootPatchMeasure univ)⁻¹ • Measure.sum (fun p : PatchShape =>
      (patchWeight p * ENNReal.ofReal (rootBias p)) •
        ((patchCellMeasure p).prod (patchRootMarkMeasure p)).map (Sigma.mk p)) := by
  unfold rootDecorationQ
  rw [rootPatchQ_shape_sum,Measure.bind_smul _ _ measurable_attachRootMark.aemeasurable,
    Measure.bind_sum _ _ measurable_attachRootMark.aemeasurable]
  congr 2
  funext p
  rw [Measure.bind_smul _ _ measurable_attachRootMark.aemeasurable]
  congr 1
  let f (x : Coordinates p.shape) : RootBlobSeed := ⟨p,x⟩
  let F (x : Coordinates p.shape × PatchRootMark p) : RootDecoration := ⟨p,x⟩
  have hf : Measurable f := WP.V5.BC.measurable_sigma_inclusion p
  have hF : Measurable F := WP.V5.BC.measurable_sigma_inclusion p
  change ((patchCellMeasure p).map f).bind attachRootMark =
    ((patchCellMeasure p).prod (patchRootMarkMeasure p)).map F
  exact mapped_independent_bind _ _ f F hf hF attachRootMark measurable_attachRootMark (fun _ => rfl)

private theorem finiteForestLaw_patch_sum :
    finiteForestLaw = (biasedRootPatchMeasure univ)⁻¹ • Measure.sum (fun p : PatchShape =>
      (patchWeight p * ENNReal.ofReal (rootBias p)) •
        (((patchCellMeasure p).prod (patchRootMarkMeasure p)).prod
          (Measure.pi fun _ : BlackPort p => ordinaryChildLaw)).map (Sigma.mk p)) := by
  unfold finiteForestLaw
  rw [markedPatch_shape_sum,Measure.bind_smul _ _ StarFactor.measurable_attachOrdinaryChildren.aemeasurable,
    Measure.bind_sum _ _ StarFactor.measurable_attachOrdinaryChildren.aemeasurable]
  congr 2
  funext p
  rw [Measure.bind_smul _ _ StarFactor.measurable_attachOrdinaryChildren.aemeasurable]
  congr 1
  let f (x : Coordinates p.shape × PatchRootMark p) : RootDecoration := ⟨p,x⟩
  let F (x : (Coordinates p.shape × PatchRootMark p) × FiniteChildren p) : FiniteForestSeed := ⟨p,x⟩
  let μ := (patchCellMeasure p).prod (patchRootMarkMeasure p)
  let ν := Measure.pi fun _ : BlackPort p => ordinaryChildLaw
  have hf : Measurable f := WP.V5.BC.measurable_sigma_inclusion p
  have hF : Measurable F := WP.V5.BC.measurable_sigma_inclusion p
  change (μ.map f).bind attachOrdinaryChildren = (μ.prod ν).map F
  exact mapped_independent_bind μ ν f F hf hF attachOrdinaryChildren
    StarFactor.measurable_attachOrdinaryChildren (fun _ => rfl)

abbrev ForestShapeAngles (p : PatchShape) (a : BlackPort p → Shape) :=
  (Coordinates p.shape × PatchRootMark p) × (∀ j : BlackPort p, Coordinates (a j))

def forestShapeSeed (p : PatchShape) (a : BlackPort p → Shape)
    (z : ForestShapeAngles p a) : FiniteForestSeed :=
  ⟨p,z.1,fun j => ⟨a j,z.2 j⟩⟩

theorem measurable_forestShapeSeed (p : PatchShape) (a : BlackPort p → Shape) :
    Measurable (forestShapeSeed p a) :=
  (WP.V5.BC.measurable_sigma_inclusion p).comp
    (measurable_fst.prodMk (Measurable.of_eval fun j =>
      (WP.V5.BC.measurable_sigma_inclusion (a j)).comp ((measurable_pi_apply j).comp measurable_snd)))

def forestShapeAngleMeasure (p : PatchShape) (a : BlackPort p → Shape) :
    Measure (ForestShapeAngles p a) :=
  ((patchCellMeasure p).prod (patchRootMarkMeasure p)).prod
    (Measure.pi fun j => cellMeasure (Real.pi / 2) (a j))

def forestShapeLeafCount (p : PatchShape) (a : BlackPort p → Shape) : ℕ :=
  redBit p + ∑ j, (a j).numLeaves

def forestShapeRawWeight (p : PatchShape) (a : BlackPort p → Shape) : ℝ≥0∞ :=
  ENNReal.ofReal (xiCrit ^ forestShapeLeafCount p a / ordinaryQ ^ 2) *
    ENNReal.ofReal (rootBias p)

private theorem half_cell_finite (s : Shape) : IsFiniteMeasure (cellMeasure (Real.pi / 2) s) := by
  constructor
  rw [← legacy_cellMeasure]
  exact WP.V5.BC.cellMeasure_univ_lt_top _ _

private theorem half_shape_product (p : PatchShape) (a : BlackPort p → Shape) :
    (Measure.pi fun j => ordinaryHalfShapeComponent (a j)) =
      (∏ j, ordinaryHalfShapeCoefficient (a j)) •
        (Measure.pi fun j => cellMeasure (Real.pi / 2) (a j)).map (fun x j => ⟨a j,x j⟩) := by
  let μ (j : BlackPort p) := cellMeasure (Real.pi / 2) (a j)
  letI (j : BlackPort p) : IsFiniteMeasure (μ j) := half_cell_finite (a j)
  letI (j : BlackPort p) : IsFiniteMeasure (ordinaryHalfShapeComponent (a j)) :=
    ordinaryHalfShapeComponent_finite (a j)
  let h (j : BlackPort p) (x : Coordinates (a j)) : FiniteTree := ⟨a j,x⟩
  have hh (j : BlackPort p) : Measurable (h j) := WP.V5.BC.measurable_sigma_inclusion (a j)
  have hp := Measure.pi_map_pi (μ := μ) (f := h) (fun j => (hh j).aemeasurable)
  change _ = (∏ j, ordinaryHalfShapeCoefficient (a j)) •
    (Measure.pi μ).map (fun (x : ∀ j, Coordinates (a j)) j => h j (x j))
  rw [hp]
  apply Measure.pi_eq
  intro S hS
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [ordinaryHalfShapeComponent,Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  rfl

/-- Before conditioning, every original discrete patch/whole-child-shape
fibre has the same total-leaf coefficient and its exact original mark. -/
theorem finiteForestLaw_angular_shape_sum :
    finiteForestLaw = (biasedRootPatchMeasure univ)⁻¹ • Measure.sum (fun p : PatchShape =>
      Measure.sum (fun a : BlackPort p → Shape =>
        forestShapeRawWeight p a • (forestShapeAngleMeasure p a).map (forestShapeSeed p a))) := by
  rw [finiteForestLaw_patch_sum]
  congr 2
  funext p
  let I := BlackPort p
  let μ := (patchCellMeasure p).prod (patchRootMarkMeasure p)
  let ν (a : I → Shape) := Measure.pi (fun j => ordinaryHalfShapeComponent (a j))
  letI (a : I → Shape) (j : I) : IsFiniteMeasure (ordinaryHalfShapeComponent (a j)) :=
    ordinaryHalfShapeComponent_finite (a j)
  letI (a : I → Shape) : IsFiniteMeasure (ν a) := inferInstanceAs
    (IsFiniteMeasure (Measure.pi fun j : I => ordinaryHalfShapeComponent (a j)))
  have hSum := ordinary_critical_half_forest_eq_shape_sum I
  change Measure.pi (fun _ : I => ordinaryChildLaw) = Measure.sum ν at hSum
  let F (z : (Coordinates p.shape × PatchRootMark p) × FiniteChildren p) : FiniteForestSeed := ⟨p,z⟩
  have hM : Measurable F := WP.V5.BC.measurable_sigma_inclusion p
  change (patchWeight p * ENNReal.ofReal (rootBias p)) •
    (μ.prod (Measure.pi fun _ : I => ordinaryChildLaw)).map F = _
  rw [hSum,Measure.prod_sum_right μ ν,Measure.map_sum hM.aemeasurable]
  let weight := patchWeight p * ENNReal.ofReal (rootBias p)
  let M (a : I → Shape) := (μ.prod (ν a)).map F
  have hSM : weight • Measure.sum M = Measure.sum (fun a => weight • M a) := by
    ext A hA
    simp only [Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ hA,ENNReal.tsum_mul_left]
  change weight • Measure.sum M = _
  rw [hSM]
  congr 1
  funext a
  let J (x : ∀ j : I, Coordinates (a j)) (j : I) : FiniteTree := ⟨a j,x j⟩
  have hJ : Measurable J :=
    Measurable.of_eval fun j => (WP.V5.BC.measurable_sigma_inclusion (a j)).comp (measurable_pi_apply j)
  let V := Measure.pi (fun j : I => cellMeasure (Real.pi / 2) (a j))
  let C := ∏ j : I, ordinaryHalfShapeCoefficient (a j)
  letI (j : I) : IsFiniteMeasure (cellMeasure (Real.pi / 2) (a j)) := half_cell_finite (a j)
  have hPair : (μ.prod V).map (Prod.map id J) = μ.prod (V.map J) := by
    rw [← Measure.map_prod_map _ _ measurable_id hJ,Measure.map_id]
  have hWeight :
      (patchWeight p * ENNReal.ofReal (rootBias p)) * C = forestShapeRawWeight p a := by
    rw [mul_right_comm,exact_patch_childShape_weight]
    rfl
  have hPi : ν a = C • V.map J := half_shape_product p a
  change weight • (μ.prod (ν a)).map F = _
  rw [hPi,Measure.prod_smul_right,Measure.map_smul _ hM.aemeasurable,smul_smul]
  change ((patchWeight p * ENNReal.ofReal (rootBias p)) * C) • (μ.prod (V.map J)).map F = _
  rw [hWeight,← hPair,Measure.map_map hM (measurable_id.prodMap hJ)]
  rfl

theorem areaBias_patchRootMark_sum (p : PatchShape) (hp : 0 < associatedCount p) :
    ENNReal.ofReal (rootBias p) • patchRootMarkMeasure p =
      (VertexRoot.totalDegree p : ℝ≥0∞)⁻¹ • Measure.sum (attachInteriorCornerPoint p) := by
  rw [patchRootMarkMeasure,← Measure.bind_smul _ _ (measurable_of_countable _).aemeasurable,
    exact_rootBias_uniformInterior p hp,
    Measure.bind_smul _ _ (measurable_of_countable _).aemeasurable]
  congr 1
  ext A hA
  rw [Measure.bind_apply hA (measurable_of_countable _).aemeasurable,
    lintegral_count,Measure.sum_apply _ hA]

/-- Conditioning keeps exactly the original total-leaf shape fibres and
does not change their angular restrictions or the complete root mark. -/
theorem authorConditionedForestLaw_angular_shape_sum (n : ℕ) :
    authorConditionedForestLaw n =
      (rootNormalizer n)⁻¹ • (biasedRootPatchMeasure univ)⁻¹ •
        Measure.sum (fun p : PatchShape => Measure.sum (fun a : BlackPort p → Shape =>
          if forestShapeLeafCount p a = n then
            forestShapeRawWeight p a • (forestShapeAngleMeasure p a).map (forestShapeSeed p a)
          else 0)) := by
  let S := {d : FiniteForestSeed | forestLeafCount d = n}
  have hS : MeasurableSet S := StarFactor.measurableSet_forestSize n
  rw [actual_author_conditionedForestLaw,finiteConditionedForestLaw,finiteForestLaw_angular_shape_sum,
    Measure.restrict_smul,Measure.restrict_sum _ hS]
  congr 3
  funext p
  rw [Measure.restrict_sum _ hS]
  congr 1
  funext a
  rw [Measure.restrict_smul,Measure.restrict_map (measurable_forestShapeSeed p a) hS]
  split_ifs with h
  · have hPre : forestShapeSeed p a ⁻¹' S = univ := Set.eq_univ_of_forall (fun _ => h)
    rw [hPre,Measure.restrict_univ]
  · have hPre : forestShapeSeed p a ⁻¹' S = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ => h)
    rw [hPre,Measure.restrict_empty,Measure.map_zero,smul_zero]

end WP.V5.Brownian.BC.FiniteForestCoding
