import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySidePriorProposal.FiniteRecipe
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.ActualMeasure
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.Probability

/-! A cyclic change of the patch boundary slot carries its original mark
and all complete child codes. It preserves the literal finite forest law,
including the original total-leaf conditioning. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open MeasureTheory Common VertexRoot CyclicReroot FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry
open scoped ENNReal

private theorem measure_map_bind_natural {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (f : α → β) (g : γ → δ) (hf : Measurable f) (hg : Measurable g)
    (K : α → Measure γ) (L : β → Measure δ) (hK : Measurable K) (hL : Measurable L)
    (h : ∀ a, (K a).map g = L (f a)) :
    (μ.bind K).map g = (μ.map f).bind L := by
  ext A hA
  rw [Measure.map_apply hg hA,Measure.bind_apply (hg hA) hK.aemeasurable,
    Measure.bind_apply hA hL.aemeasurable]
  let F (b : β) := L b A
  have hF : Measurable F := (Measure.measurable_coe hA).comp hL
  change _ = ∫⁻ b, F b ∂(μ.map f)
  rw [lintegral_map hF hf]
  apply lintegral_congr
  intro a
  dsimp only [F]
  rw [← h a,Measure.map_apply hg hA]

private theorem scaledCount_measurePreserving {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ β) (he : Measurable e) (c : ℝ≥0∞) :
    MeasurePreserving e (c • Measure.count) (c • Measure.count) := by
  refine ⟨he,?_⟩
  rw [Measure.map_smul _ he.aemeasurable]
  congr 1
  ext A hA
  rw [Measure.map_apply he hA,Measure.count_apply (he hA),Measure.count_apply hA,
    Set.encard_preimage_of_bijective e.bijective]

private theorem successorRedPiece_eq (p : PatchShape) : RedPiece p = RedPiece (successorPatch p) := by
  cases p with
  | mk s l => cases l <;> rfl

def successorInteriorIndex (p : PatchShape) : InteriorIndex p ≃ InteriorIndex (successorPatch p) :=
  Equiv.sumCongr (successorCubicEquiv p.shape) (Equiv.cast (successorRedPiece_eq p))

def successorInteriorCorner (p : PatchShape) : (i : InteriorIndex p) →
    Fin (interiorDegree p i) ≃ Fin (interiorDegree (successorPatch p) (successorInteriorIndex p i))
  | .inl i => if leftSpineCubic p.shape i then (finRotate 3).symm else Equiv.refl _
  | .inr _ => Equiv.refl _

def successorPatchRootMark (p : PatchShape) : PatchRootMark p ≃ PatchRootMark (successorPatch p) :=
  Equiv.sigmaCongr (successorInteriorIndex p) (fun i =>
    (successorInteriorCorner p i).prodCongr (Equiv.refl Triangle))

theorem measurable_successorPatchRootMark (p : PatchShape) : Measurable (successorPatchRootMark p) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro i
  exact (WP.V5.BC.measurable_sigma_inclusion (successorInteriorIndex p i)).comp
    (((measurable_of_countable (successorInteriorCorner p i)).comp measurable_fst).prodMk measurable_snd)

theorem successorPatchRootMark_measurePreserving (p : PatchShape) :
    MeasurePreserving (successorPatchRootMark p)
      (patchRootMarkMeasure p) (patchRootMarkMeasure (successorPatch p)) := by
  let p' := successorPatch p
  have hI : MeasurePreserving (successorInteriorIndex p) (uniformInterior p) (uniformInterior p') := by
    unfold uniformInterior
    rw [successorPatch_associatedCount]
    exact scaledCount_measurePreserving _ (measurable_of_countable _) _
  have hK (i : InteriorIndex p) :
      (attachInteriorCornerPoint p i).map (successorPatchRootMark p) =
        attachInteriorCornerPoint p' (successorInteriorIndex p i) := by
    let j := successorInteriorIndex p i
    have hCorner : MeasurePreserving (successorInteriorCorner p i)
        (interiorCornerLaw p i) (interiorCornerLaw p' j) := by
      cases i <;> exact scaledCount_measurePreserving _ (measurable_of_countable _) _
    letI := interiorCornerLaw_probability p i
    letI := triangleProbability_probability
    let E := (successorInteriorCorner p i).prodCongr (Equiv.refl Triangle)
    have hE : MeasurePreserving E ((interiorCornerLaw p i).prod triangleProbability)
        ((interiorCornerLaw p' j).prod triangleProbability) :=
      hCorner.prod (MeasurePreserving.id triangleProbability)
    unfold attachInteriorCornerPoint
    rw [Measure.map_map (measurable_successorPatchRootMark p) (WP.V5.BC.measurable_sigma_inclusion i)]
    let fj (x : Fin (interiorDegree p' j) × Triangle) : PatchRootMark p' := ⟨j,x⟩
    have hFj : Measurable fj := WP.V5.BC.measurable_sigma_inclusion j
    change ((interiorCornerLaw p i).prod triangleProbability).map (fj ∘ E) = _
    rw [← Measure.map_map hFj hE.measurable,hE.map_eq]
  refine ⟨measurable_successorPatchRootMark p,?_⟩
  unfold patchRootMarkMeasure
  rw [measure_map_bind_natural _ _ _ hI.measurable (measurable_successorPatchRootMark p)
    _ _ (measurable_of_countable _) (measurable_of_countable _) hK,hI.map_eq]

def successorMarkedPatch (d : RootDecoration) : RootDecoration :=
  ⟨successorPatch d.1,successorCoordinates d.1.shape d.2.1,successorPatchRootMark d.1 d.2.2⟩

theorem measurable_successorMarkedPatch : Measurable successorMarkedPatch := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  exact (WP.V5.BC.measurable_sigma_inclusion (successorPatch p)).comp
    (((successorCoordinates p.shape).measurable.comp measurable_fst).prodMk
      ((measurable_successorPatchRootMark p).comp measurable_snd))

theorem successorMarkedPatch_measurePreserving :
    MeasurePreserving successorMarkedPatch rootDecorationQ rootDecorationQ := by
  have hK (d : RootBlobSeed) :
      (attachRootMark d).map successorMarkedPatch = attachRootMark (successorRootBlob d) := by
    let f (m : PatchRootMark d.1) : RootDecoration := ⟨d.1,d.2,m⟩
    let f' (m : PatchRootMark (successorPatch d.1)) : RootDecoration :=
      ⟨successorPatch d.1,successorCoordinates d.1.shape d.2,m⟩
    have hf : Measurable f := (WP.V5.BC.measurable_sigma_inclusion d.1).comp
      (measurable_const.prodMk measurable_id)
    have hf' : Measurable f' := (WP.V5.BC.measurable_sigma_inclusion (successorPatch d.1)).comp
      (measurable_const.prodMk measurable_id)
    unfold attachRootMark
    rw [Measure.map_map measurable_successorMarkedPatch hf]
    change (patchRootMarkMeasure d.1).map (f' ∘ successorPatchRootMark d.1) = _
    rw [← Measure.map_map hf' (measurable_successorPatchRootMark d.1),
      (successorPatchRootMark_measurePreserving d.1).map_eq]
    rfl
  refine ⟨measurable_successorMarkedPatch,?_⟩
  unfold rootDecorationQ
  rw [measure_map_bind_natural _ _ _ measurable_successorRootBlob measurable_successorMarkedPatch
    _ _ measurable_attachRootMark measurable_attachRootMark hK,successorRootBlob_rootPatchQ_map]

def successorForestChildren (p : PatchShape) :
    FiniteChildren p ≃ᵐ FiniteChildren (successorPatch p) :=
  MeasurableEquiv.piCongrLeft (fun _ => FiniteTree) (successorBlackPortEquiv p)

def successorFiniteForest (d : FiniteForestSeed) : FiniteForestSeed :=
  let e := successorMarkedPatch ⟨d.1,d.2.1⟩
  ⟨e.1,e.2,successorForestChildren d.1 d.2.2⟩

theorem measurable_successorFiniteForest : Measurable successorFiniteForest := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  exact (WP.V5.BC.measurable_sigma_inclusion (successorPatch p)).comp
    ((((successorCoordinates p.shape).measurable.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_successorPatchRootMark p).comp (measurable_snd.comp measurable_fst))).prodMk
      ((successorForestChildren p).measurable.comp measurable_snd))

theorem successorForestChildren_apply (p : PatchShape) (c : FiniteChildren p)
    (j : BlackPort p) :
    successorForestChildren p c (successorBlackPortEquiv p j) = c j :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => FiniteTree) _ c j

theorem successorFiniteForest_leafCount (d : FiniteForestSeed) :
    forestLeafCount (successorFiniteForest d) = forestLeafCount d := by
  let val (p : BlackPort (successorPatch d.1)) :=
    (successorForestChildren d.1 d.2.2 p).1.numLeaves
  change redBit (successorPatch d.1) + ∑ p, val p =
    redBit d.1 + ∑ p : BlackPort d.1, (d.2.2 p).1.numLeaves
  rw [successorPatch_redBit,← (successorBlackPortEquiv d.1).sum_comp val]
  apply congrArg (fun n => redBit d.1 + n)
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun t : FiniteTree => t.1.numLeaves) (successorForestChildren_apply d.1 d.2.2 p)

theorem successorFiniteForest_measurePreserving :
    MeasurePreserving successorFiniteForest finiteForestLaw finiteForestLaw := by
  have hK (d : RootDecoration) :
      (attachOrdinaryChildren d).map successorFiniteForest =
        attachOrdinaryChildren (successorMarkedPatch d) := by
    let f (c : FiniteChildren d.1) : FiniteForestSeed := ⟨d.1,d.2,c⟩
    let f' (c : FiniteChildren (successorPatch d.1)) : FiniteForestSeed :=
      ⟨(successorMarkedPatch d).1,(successorMarkedPatch d).2,c⟩
    have hf : Measurable f := (WP.V5.BC.measurable_sigma_inclusion d.1).comp
      (measurable_const.prodMk measurable_id)
    have hf' : Measurable f' := (WP.V5.BC.measurable_sigma_inclusion (successorPatch d.1)).comp
      (measurable_const.prodMk measurable_id)
    unfold attachOrdinaryChildren
    rw [Measure.map_map measurable_successorFiniteForest hf]
    change (Measure.pi (fun _ : BlackPort d.1 => ordinaryChildLaw)).map
      (f' ∘ successorForestChildren d.1) = _
    rw [← Measure.map_map hf' (successorForestChildren d.1).measurable]
    rw [show (Measure.pi (fun _ : BlackPort d.1 => ordinaryChildLaw)).map
        (successorForestChildren d.1) =
        Measure.pi (fun _ : BlackPort (successorPatch d.1) => ordinaryChildLaw) from
      Measure.pi_map_piCongrLeft (β := fun _ : BlackPort (successorPatch d.1) => FiniteTree)
        (successorBlackPortEquiv d.1) (fun _ => ordinaryChildLaw)]
    rfl
  refine ⟨measurable_successorFiniteForest,?_⟩
  unfold finiteForestLaw
  rw [measure_map_bind_natural _ _ _ measurable_successorMarkedPatch measurable_successorFiniteForest
    _ _ StarFactor.measurable_attachOrdinaryChildren StarFactor.measurable_attachOrdinaryChildren hK,
    successorMarkedPatch_measurePreserving.map_eq]

theorem successorFiniteForest_conditioned_measurePreserving (n : ℕ) :
    MeasurePreserving successorFiniteForest (authorConditionedForestLaw n)
      (authorConditionedForestLaw n) := by
  refine ⟨measurable_successorFiniteForest,?_⟩
  rw [actual_author_conditionedForestLaw,finiteConditionedForestLaw,
    Measure.map_smul _ measurable_successorFiniteForest.aemeasurable]
  congr 1
  let S := {d | forestLeafCount d = n}
  have hS : MeasurableSet S := StarFactor.measurable_forestLeafCount (measurableSet_singleton n)
  have hInv : successorFiniteForest ⁻¹' S = S := Set.ext fun d => by
    change forestLeafCount (successorFiniteForest d) = n ↔ forestLeafCount d = n
    rw [successorFiniteForest_leafCount]
  change (finiteForestLaw.restrict S).map successorFiniteForest = finiteForestLaw.restrict S
  calc
    _ = (finiteForestLaw.restrict (successorFiniteForest ⁻¹' S)).map successorFiniteForest := by
      rw [hInv]
    _ = (finiteForestLaw.map successorFiniteForest).restrict S :=
      (Measure.restrict_map measurable_successorFiniteForest hS).symm
    _ = _ := by rw [successorFiniteForest_measurePreserving.map_eq]

end WP.V5.Brownian.BC.FiniteForestCoding
