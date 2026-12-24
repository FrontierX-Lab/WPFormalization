import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLineMapDetection

/-! Local comparisons of actual framed lines glue once they restrict
to a single comparison on a dense genuine open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.Pullback WP.Geometry.ModuleHomSheaf.Gluing
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  {M N : X.Modules} {ι : Type} (U : ι → X.Opens) (V : X.Opens)
  (hDense : Dense (V : Set X))

private def restrictionFrame {W T : X.Opens} (h : W ≤ T)
    (a : unit T.toScheme ≅ (Scheme.Modules.pullback T.ι).obj M) :
    unit W.toScheme ≅ (Scheme.Modules.restrictFunctor W.ι).obj M := by
  let p := X.homOfLE h
  have hp : p ≫ T.ι = W.ι := Scheme.homOfLE_ι X h
  let E := (Scheme.Modules.pullbackComp p T.ι).app M ≪≫
    (Scheme.Modules.pullbackCongr hp).app M ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app M).symm
  exact (unitPullbackIso p).symm ≪≫ (Scheme.Modules.pullback p).mapIso a ≪≫ E

set_option maxHeartbeats 1500000 in
-- Pull back the dense open through the actual open inclusion of the pairwise chart intersection.
omit [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsNoetherian X] in
private theorem openRefinement_range {W : X.Opens} :
    Set.range (X.homOfLE (show W ⊓ V ≤ W from inf_le_left)) = W.ι ⁻¹' (V : Set X) := by
  ext x
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    simpa only [Set.mem_preimage, Scheme.homOfLE_apply', Scheme.Opens.ι_apply] using hy.2
  · intro hx
    refine ⟨⟨x.val, x.property, hx⟩, ?_⟩
    rw [Scheme.homOfLE_apply']
    rfl

set_option maxHeartbeats 2800000 in
-- Compare actual Hom restrictions on the chart intersection using schematic dominance.
include hDense in
private theorem equalOnOverlap_of_dense {W : X.Opens}
    (a : unit W.toScheme ≅ (Scheme.Modules.restrictFunctor W.ι).obj M)
    (b : unit W.toScheme ≅ (Scheme.Modules.restrictFunctor W.ι).obj N)
    (s t : HomSection X M N W)
    (h : restrict X M N (show W ⊓ V ≤ W from inf_le_left) s =
      restrict X M N (show W ⊓ V ≤ W from inf_le_left) t) : s = t := by
  let W' := W ⊓ V
  let h' : W' ≤ W := inf_le_left
  let d := X.homOfLE h'
  let E := homSectionSchemeEquiv X M N W
  let P := Scheme.Modules.restrictFunctor d
  let Q := Scheme.Modules.pullback d
  let M₀ := (Scheme.Modules.restrictFunctor W.ι).obj M
  let N₀ := (Scheme.Modules.restrictFunctor W.ι).obj N
  let J := nestedRestrictionIso X h'
  let K := Scheme.Modules.restrictFunctorIsoPullback d
  let : IsReduced W.toScheme := isReduced_of_isOpenImmersion W.ι
  let : NoetherianSpace W'.toScheme :=
    W'.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let : QuasiCompact d := ⟨fun _ _ _ ↦ NoetherianSpace.isCompact _⟩
  let : IsDominant d := ⟨by
    change Dense (Set.range d)
    rw [openRefinement_range V]
    exact hDense.preimage W.ι.isOpenMap⟩
  let : IsSchemeTheoreticallyDominant d := IsSchemeTheoreticallyDominant.of_isDominant d
  have hEq := congrArg (homSectionSchemeEquiv X M N W') h
  rw [homSectionSchemeEquiv_restrict, homSectionSchemeEquiv_restrict] at hEq
  have hP : P.map (E s) = P.map (E t) :=
    (cancel_mono (J.inv.app N)).mp ((cancel_epi (J.hom.app M)).mp hEq)
  have hQ : Q.map (E s) = Q.map (E t) := by
    apply (cancel_epi (K.hom.app M₀)).mp
    rw [← K.hom.naturality, ← K.hom.naturality, hP]
  let C : Unit → W.toScheme.Opens := fun _ ↦ ⊤
  have hC : iSup C = ⊤ := by simp [C]
  apply E.injective
  exact actualSchematicallyDominant_detects_framedModuleMaps d M₀ N₀ C hC
    (fun i ↦ (unitPullbackIso (C i).ι).symm ≪≫ (Scheme.Modules.pullback (C i).ι).mapIso a)
    (fun i ↦ (unitPullbackIso (C i).ι).symm ≪≫ (Scheme.Modules.pullback (C i).ι).mapIso b) hQ

set_option maxHeartbeats 2000000 in
-- Pairwise agreement follows from the single comparison on the dense open, then use actual Hom descent.
include hDense in
/-- When actual affine chart comparisons have the same restriction on
a dense open, they assemble into one global isomorphism of the framed
line modules and recover each original chart comparison. -/
theorem actualFramedLineIso_glue_of_denseOpen
    (hU : iSup U = ⊤)
    (a : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj M)
    (b : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj N)
    (s : ∀ i, M.over (U i) ≅ N.over (U i)) (t : M.over V ≅ N.over V)
    (h : ∀ i, restrict X M N (show U i ⊓ V ≤ U i from inf_le_left) (s i).hom =
      restrict X M N (show U i ⊓ V ≤ V from inf_le_right) t.hom) :
    ∃ ψ : M ≅ N, ∀ i, ψ.hom.over (U i) = (s i).hom := by
  apply exists_globalIso X M N U hU s
  intro i j
  let W := U i ⊓ U j
  let W' := W ⊓ V
  let hi : W ≤ U i := inf_le_left
  let hj : W ≤ U j := inf_le_right
  let hi' : W' ≤ U i ⊓ V := inf_le_inf hi le_rfl
  let hj' : W' ≤ U j ⊓ V := inf_le_inf hj le_rfl
  have hFrameM := restrictionFrame hi (a i)
  have hFrameN := restrictionFrame hi (b i)
  apply equalOnOverlap_of_dense V hDense hFrameM hFrameN
  have hL := congrArg (restrict X M N hi') (h i)
  have hR := congrArg (restrict X M N hj') (h j)
  simp only [restrict_comp] at hL hR ⊢
  exact hL.trans hR.symm

end WP.AlgebraicGeometry.MarkedCurves
