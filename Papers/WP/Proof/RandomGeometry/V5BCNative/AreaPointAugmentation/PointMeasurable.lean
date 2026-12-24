import Papers.WP.Proof.RandomGeometry.V5BCNative.AreaPointAugmentation.CornerRotation
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootTv.Borel

/-! Joint Borel maps on the ORIGINAL point-carrying measurable spaces.
The sum/product exchange is proved using standard-Borel injectivity, while
its actual maps are the literal sigma constructors and projections. -/
noncomputable section
namespace WP.V5.Brownian.BC.AreaPointAugmentation
open Common VertexRoot FiniteUniformRootMark FiniteAnySidePriorProposal
open FiniteAnySideBaseProposal MeasureTheory Set
open WP.V5.Brownian.BC.Geometry CyclicReroot

private theorem measurable_sigma_prod_sections {I C Y : Type*} [Countable I]
    {B : I → Type*} [∀ i, MeasurableSpace (B i)] [∀ i, StandardBorelSpace (B i)]
    [MeasurableSpace C] [StandardBorelSpace C] [MeasurableSpace Y]
    (f : Sigma B × C → Y)
    (h : ∀ i, Measurable (fun p : B i × C => f (⟨i,p.1⟩,p.2))) : Measurable f := by
  let e : (Σ i, B i × C) ≃ (Sigma B × C) :=
    { toFun := fun q => (⟨q.1,q.2.1⟩,q.2.2)
      invFun := fun p => ⟨p.1.1,(p.1.2,p.2)⟩
      left_inv := by rintro ⟨i,x,y⟩; rfl
      right_inv := by rintro ⟨⟨i,x⟩,y⟩; rfl }
  let := RootTV.countableSigma_standardBorel (B := B)
  let := RootTV.countableSigma_standardBorel (B := fun i => B i × C)
  have hem : Measurable e := by
    apply WP.V5.BC.measurable_sigma_sections
    intro i
    exact ((WP.V5.BC.measurable_sigma_inclusion i).comp measurable_fst).prodMk measurable_snd
  have hemb := hem.measurableEmbedding e.injective
  have hid : Measurable (e ∘ e.symm) := by
    have he : e ∘ e.symm = id := by funext p;exact e.apply_symm_apply p
    rw [he]; exact measurable_id
  have hinv : Measurable e.symm := hemb.measurable_comp_iff.mp hid
  have hm : Measurable (f ∘ e) := WP.V5.BC.measurable_sigma_sections _ h
  have hc := hm.comp hinv
  have he : (f ∘ e) ∘ e.symm = f := by funext p;exact congrArg f (e.apply_symm_apply p)
  exact Eq.mp (congrArg Measurable he) hc

instance finiteMark_standardBorel (s : Shape) : StandardBorelSpace (Mark s) :=
  RootTV.countableSigma_standardBorel

instance markedCode_standardBorel : StandardBorelSpace MarkedCode :=
  RootTV.countableSigma_standardBorel

instance finiteForest_standardBorel : StandardBorelSpace FiniteForestSeed :=
  RootTV.countableSigma_standardBorel

theorem measurable_markedPoint : Measurable markedPoint := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  have hm : Measurable (fun m : Mark s => m.2.2) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro i
    exact measurable_snd
  exact hm.comp measurable_snd

theorem measurable_forestPoint : Measurable forestPoint := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  have hm : Measurable (fun m : PatchRootMark p => m.2.2) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro i
    exact measurable_snd
  exact hm.comp (measurable_snd.comp measurable_fst)

/-- Fresh point in the SAME selected source vertex/corner and angle array. -/
theorem measurable_replaceMarkedPoint :
    Measurable (fun p : MarkedCode × Triangle => replaceMarkedPoint p.1 p.2) := by
  apply measurable_sigma_prod_sections
  intro s
  have hm : Measurable (fun p : Mark s × Triangle =>
      (⟨p.1.1,(p.1.2.1,p.2)⟩ : Mark s)) := by
    apply measurable_sigma_prod_sections
    intro i
    exact (WP.V5.BC.measurable_sigma_inclusion i).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (WP.V5.BC.measurable_sigma_inclusion s).comp
    ((measurable_fst.comp measurable_fst).prodMk
      (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

/-- Fresh point in the SAME root patch, with ALL ordinary children unchanged. -/
theorem measurable_replaceForestPoint :
    Measurable (fun p : FiniteForestSeed × Triangle => replaceForestPoint p.1 p.2) := by
  apply measurable_sigma_prod_sections
  intro p
  have hm : Measurable (fun q : PatchRootMark p × Triangle =>
      (⟨q.1.1,(q.1.2.1,q.2)⟩ : PatchRootMark p)) := by
    apply measurable_sigma_prod_sections
    intro i
    exact (WP.V5.BC.measurable_sigma_inclusion i).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (WP.V5.BC.measurable_sigma_inclusion p).comp
    ((((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
      (hm.comp (((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk
        measurable_snd))).prodMk (measurable_snd.comp measurable_fst))

theorem measurable_finiteMarkedPort : Measurable finiteMarkedPort := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  have hm : Measurable (fun m : Mark s => finiteMarkedPort ⟨s,(0,m)⟩) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro i
    have hc : Measurable (fun c : Fin (indexDegree i) =>
        finiteMarkedPort ⟨s,(0,⟨i,(c,triangleSide 0 0)⟩)⟩) := measurable_of_countable _
    convert hc.comp measurable_fst using 1
    funext m
    apply Fin.ext
    rfl
  convert hm.comp measurable_snd using 1
  funext d
  apply Fin.ext
  rfl

theorem measurable_forestMarkedPort : Measurable forestMarkedPort := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  have hm : Measurable (fun m : PatchRootMark p =>
      (⟨m.2.1.val,lt_of_lt_of_le m.2.1.isLt (by cases m.1 <;> norm_num [interiorDegree])⟩ : Fin 3)) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro i
    have hc : Measurable (fun c : Fin (interiorDegree p i) =>
        (⟨c.val,lt_of_lt_of_le c.isLt (by cases i <;> norm_num [interiorDegree])⟩ : Fin 3)) :=
      measurable_of_countable _
    exact hc.comp measurable_fst
  exact hm.comp (measurable_snd.comp measurable_fst)

theorem measurable_rootTurn :
    Measurable (fun p : MarkedCode × FiniteForestSeed => rootTurn p.1 p.2) :=
  (measurable_of_countable (fun q : Fin 3 × Fin 3 => q.1-q.2)).comp
    ((measurable_finiteMarkedPort.comp measurable_fst).prodMk
      (measurable_forestMarkedPort.comp measurable_snd))

def rotatePoint (r : Fin 3) (z : Triangle) : Triangle := triangleCycle^[r.val] z

theorem measurable_rotatePoint :
    Measurable (fun p : Fin 3 × Triangle => rotatePoint p.1 p.2) := by
  have he : (fun p : Fin 3 × Triangle => rotatePoint p.1 p.2) =
      fun p => if p.1=0 then p.2 else if p.1=1 then triangleCycle p.2
        else triangleCycle (triangleCycle p.2) := by
    funext p
    rcases p with ⟨r,z⟩
    fin_cases r <;> simp [rotatePoint,Function.iterate_succ_apply]
  rw [he]
  have ht := triangleCycleMeasurableEquiv.measurable
  exact Measurable.ite (measurable_fst (measurableSet_singleton 0)) measurable_snd
    (Measurable.ite (measurable_fst (measurableSet_singleton 1))
      (ht.comp measurable_snd) (ht.comp (ht.comp measurable_snd)))

/-- Resample one genuine uniform ideal-triangle point and record its
corner-forced rotation on the other actual root. Every other field remains. -/
def augmentPoints (p : (MarkedCode × FiniteForestSeed) × Triangle) :
    MarkedCode × FiniteForestSeed :=
  (replaceMarkedPoint p.1.1 p.2,
    replaceForestPoint p.1.2 (rotatePoint (rootTurn p.1.1 p.1.2) p.2))

theorem measurable_augmentPoints : Measurable augmentPoints :=
  (measurable_replaceMarkedPoint.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
  (measurable_replaceForestPoint.comp ((measurable_snd.comp measurable_fst).prodMk
    (measurable_rotatePoint.comp
      ((measurable_rootTurn.comp measurable_fst).prodMk measurable_snd))))

end WP.V5.Brownian.BC.AreaPointAugmentation
