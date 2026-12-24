import Papers.WP.Proof.RandomGeometry.V5BCNative.AreaPointAugmentation.SourceRefresh
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.SizeMeasurable
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.OrdinaryKernels

/-! OWN exact refresh invariance for the original full finite forest law,
including ALL ordinary children and its exact total-leaf conditioning. -/
noncomputable section
namespace WP.V5.Brownian.BC.AreaPointAugmentation
open Common VertexRoot FiniteAnySidePriorProposal MeasureTheory Set
open WP.V5.Brownian.BC.Geometry

/-- The actual forest root point refresh leaves all child coordinates intact. -/
def forestPointKernel (d : FiniteForestSeed) : Measure FiniteForestSeed :=
  triangleProbability.map (replaceForestPoint d)

theorem measurable_forestPointKernel : Measurable forestPointKernel := by
  let := triangleProbability_probability
  exact measurable_map_sections _ _ measurable_replaceForestPoint

private def insertForest (d : RootBlobSeed) (i : InteriorIndex d.1)
    (p : (Fin (interiorDegree d.1 i) × Triangle) × FiniteChildren d.1) : FiniteForestSeed :=
  ⟨d.1,((d.2,⟨i,p.1⟩),p.2)⟩

private theorem measurable_insertForest (d : RootBlobSeed) (i : InteriorIndex d.1) :
    Measurable (insertForest d i) :=
  (WP.V5.BC.measurable_sigma_inclusion d.1).comp
    ((measurable_const.prodMk
      ((WP.V5.BC.measurable_sigma_inclusion i).comp measurable_fst)).prodMk measurable_snd)

private def fixedInteriorForest (d : RootBlobSeed) (i : InteriorIndex d.1) :
    Measure FiniteForestSeed :=
  ((((interiorCornerLaw d.1 i).prod triangleProbability).prod
    (Measure.pi (fun _ : BlackPort d.1 => ordinaryChildLaw)))).map (insertForest d i)

private theorem interior_forest_refresh (d : RootBlobSeed) (i : InteriorIndex d.1) :
    (fixedInteriorForest d i).bind forestPointKernel=fixedInteriorForest d i := by
  let := triangleProbability_probability
  let ρ : Measure (FiniteChildren d.1) := Measure.pi (fun _ : BlackPort d.1 => ordinaryChildLaw)
  let g : (Fin (interiorDegree d.1 i) × FiniteChildren d.1) × Triangle → FiniteForestSeed :=
    fun p => insertForest d i ((p.1.1,p.2),p.1.2)
  have hg : Measurable g := (measurable_insertForest d i).comp
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
  have he : fixedInteriorForest d i=(((interiorCornerLaw d.1 i).prod ρ).prod
      triangleProbability).map g := by
    have ht := actual_triple_exchange (interiorCornerLaw d.1 i) ρ triangleProbability
    have hh := congrArg (fun m => m.map (insertForest d i)) ht
    rw [Measure.map_map (f := fun p : (Fin (interiorDegree d.1 i) × FiniteChildren d.1) × Triangle =>
        ((p.1.1,p.2),p.1.2))
      (measurable_insertForest d i)
      (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))] at hh
    exact hh.symm
  rw [he]
  apply actual_mapped_product_point_refresh _ _ g hg forestPointKernel
    measurable_forestPointKernel
  intro c z
  rw [Measure.map_map (f := Prod.mk c) hg (measurable_const.prodMk measurable_id)]
  rfl

private theorem attachRoot_children_expansion (d : RootBlobSeed) :
    (attachRootMark d).bind attachOrdinaryChildren =
      (uniformInterior d.1).bind (fixedInteriorForest d) := by
  have hm : Measurable (fun m : PatchRootMark d.1 => (⟨d.1,(d.2,m)⟩ : RootDecoration)) :=
    (WP.V5.BC.measurable_sigma_inclusion d.1).comp
      (measurable_const.prodMk measurable_id)
  rw [attachRootMark,bind_after_map _ _ _ hm StarFactor.measurable_attachOrdinaryChildren]
  change (((uniformInterior d.1).bind (attachInteriorCornerPoint d.1)).bind
    (fun m : PatchRootMark d.1 => attachOrdinaryChildren ⟨d.1,(d.2,m)⟩)) = _
  rw [Measure.bind_bind (g := fun m : PatchRootMark d.1 =>
    attachOrdinaryChildren ⟨d.1,(d.2,m)⟩) (measurable_of_countable _).aemeasurable
    (StarFactor.measurable_attachOrdinaryChildren.comp hm).aemeasurable]
  apply Measure.bind_congr_right
  apply Filter.Eventually.of_forall
  intro i
  change ((((interiorCornerLaw d.1 i).prod triangleProbability).map (Sigma.mk i)).bind
    (fun m : PatchRootMark d.1 => attachOrdinaryChildren ⟨d.1,(d.2,m)⟩)) = _
  rw [bind_after_map _ _ (fun m : PatchRootMark d.1 =>
    attachOrdinaryChildren ⟨d.1,(d.2,m)⟩) (WP.V5.BC.measurable_sigma_inclusion i)
    (StarFactor.measurable_attachOrdinaryChildren.comp hm)]
  rw [fixedInteriorForest,product_map_as_bind _ _ _ (measurable_insertForest d i)]
  rfl

private theorem actual_root_children_point_refresh (d : RootBlobSeed) :
    ((attachRootMark d).bind attachOrdinaryChildren).bind forestPointKernel =
      (attachRootMark d).bind attachOrdinaryChildren := by
  rw [attachRoot_children_expansion]
  exact refresh_bind _ _ _ (measurable_of_countable _) measurable_forestPointKernel
    (interior_forest_refresh d)

theorem actual_finiteForestLaw_point_refresh :
    finiteForestLaw.bind forestPointKernel=finiteForestLaw := by
  rw [finiteForestLaw,rootDecorationQ,Measure.bind_bind measurable_attachRootMark.aemeasurable
    StarFactor.measurable_attachOrdinaryChildren.aemeasurable]
  exact refresh_bind _ _ _
    ((Measure.measurable_bind' StarFactor.measurable_attachOrdinaryChildren).comp
      measurable_attachRootMark) measurable_forestPointKernel actual_root_children_point_refresh

theorem actual_finiteConditionedForestLaw_point_refresh (n : ℕ) :
    (finiteConditionedForestLaw n).bind forestPointKernel=finiteConditionedForestLaw n := by
  rw [finiteConditionedForestLaw,Measure.bind_smul _ _ measurable_forestPointKernel.aemeasurable]
  congr 1
  change ((finiteForestLaw.restrict {d | forestLeafCount d=n}).bind
    (fun d => triangleProbability.map (replaceForestPoint d))) = _
  let := triangleProbability_probability
  rw [actual_refresh_restrict _ _ _ measurable_replaceForestPoint _
    (StarFactor.measurableSet_forestSize n) (fun _ _ => Iff.rfl)]
  rw [show (finiteForestLaw.bind (fun d => triangleProbability.map (replaceForestPoint d)))=
      finiteForestLaw from actual_finiteForestLaw_point_refresh]

theorem actual_authorConditionedForestLaw_point_refresh (n : ℕ) :
    (authorConditionedForestLaw n).bind forestPointKernel=authorConditionedForestLaw n := by
  rw [actual_author_conditionedForestLaw]
  exact actual_finiteConditionedForestLaw_point_refresh n

end WP.V5.Brownian.BC.AreaPointAugmentation
