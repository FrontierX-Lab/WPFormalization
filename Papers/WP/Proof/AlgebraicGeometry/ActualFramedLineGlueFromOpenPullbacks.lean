import Papers.WP.Proof.AlgebraicGeometry.ActualHomSectionPullbackRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLineDenseOpenGluing

/-! Genuine open pullback comparisons glue through their actual
Hom-section restrictions on the dense common open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Gluing
open WP.Geometry.ModuleHomSheaf.LineFrame

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} (M N : X.Modules)

/-- The genuine isomorphism of the two open pullbacks, viewed as an
isomorphism of the actual over-site modules. -/
def actualOpenPullbackIsoToOver (U : X.Opens)
    (a : (Scheme.Modules.pullback U.ι).obj M ≅ (Scheme.Modules.pullback U.ι).obj N) :
    M.over U ≅ N.over U :=
  let ρ := Scheme.Modules.restrictFunctorIsoPullback U.ι
  let E := Scheme.Modules.overFunctorEquiv U
  (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso
    (E.app M ≪≫ ρ.app M ≪≫ a ≪≫ (ρ.app N).symm ≪≫ (E.app N).symm)

set_option maxRecDepth 2100 in
set_option maxHeartbeats 1950000 in
-- The over-site equivalence preserves the same actual sheaf isomorphism component.
/-- The over-site morphism is read by the canonical Hom equivalence
as the supplied genuine pullback morphism. -/
theorem actualHomSectionPullback_openPullbackIsoToOver (U : X.Opens)
    (a : (Scheme.Modules.pullback U.ι).obj M ≅ (Scheme.Modules.pullback U.ι).obj N) :
    actualHomSectionPullback M N U (actualOpenPullbackIsoToOver M N U a).hom = a.hom := by
  let ρ := Scheme.Modules.restrictFunctorIsoPullback U.ι
  let E := Scheme.Modules.overFunctorEquiv U
  let B := (Scheme.Modules.overEquiv U).fullyFaithfulFunctor
  let g := E.app M ≪≫ ρ.app M ≪≫ a ≪≫ (ρ.app N).symm ≪≫ (E.app N).symm
  let t := (B.preimageIso g).hom
  have ht : (Scheme.Modules.overEquiv U).functor.map t = g.hom := B.map_preimage _
  change (ρ.app M).inv ≫ (E.app M).inv ≫ (Scheme.Modules.overEquiv U).functor.map t ≫
    (E.app N).hom ≫ (ρ.app N).hom = _
  rw [ht]
  simp only [g, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [Iso.inv_hom_id, Category.comp_id]

variable [IsReduced X] [IsNoetherian X] {ι : Type} (U : ι → X.Opens) (V : X.Opens)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 2550000 in
-- Apply the exact Hom transport to both open restrictions and use genuine dense open descent.
/-- Open pullback comparisons that agree over their actual
intersections with a dense open glue to a genuine global module
isomorphism recovering every original open comparison. -/
theorem actualFramedLineIso_glue_of_denseOpenPullbacks
    (hDense : Dense (V : Set X)) (hU : iSup U = ⊤)
    (a : ∀ i, SheafOfModules.unit (U i).toScheme.ringCatSheaf ≅
      (Scheme.Modules.pullback (U i).ι).obj M)
    (b : ∀ i, SheafOfModules.unit (U i).toScheme.ringCatSheaf ≅
      (Scheme.Modules.pullback (U i).ι).obj N)
    (s : ∀ i, (Scheme.Modules.pullback (U i).ι).obj M ≅ (Scheme.Modules.pullback (U i).ι).obj N)
    (t : (Scheme.Modules.pullback V.ι).obj M ≅ (Scheme.Modules.pullback V.ι).obj N)
    (h : ∀ i,
      let j₁ : U i ⊓ V ≤ U i := inf_le_left
      let j₂ : U i ⊓ V ≤ V := inf_le_right
      let C₁ := actualOpenInclusionPullbackPath j₁
      let C₂ := actualOpenInclusionPullbackPath j₂
      C₁.hom.app M ≫ (Scheme.Modules.pullback (X.homOfLE j₁)).map (s i).hom ≫ C₁.inv.app N =
        C₂.hom.app M ≫ (Scheme.Modules.pullback (X.homOfLE j₂)).map t.hom ≫ C₂.inv.app N) :
    ∃ ψ : M ≅ N,
      (∀ i, actualHomSectionPullback M N (U i) (ψ.hom.over (U i)) = (s i).hom) ∧
      (Scheme.Modules.pullback V.ι).map ψ.hom = t.hom := by
  let s' (i : ι) := actualOpenPullbackIsoToOver M N (U i) (s i)
  let t' := actualOpenPullbackIsoToOver M N V t
  have hAgree (i : ι) : restrict X M N (show U i ⊓ V ≤ U i from inf_le_left) (s' i).hom =
      restrict X M N (show U i ⊓ V ≤ V from inf_le_right) t'.hom := by
    apply (actualHomSectionPullback M N (U i ⊓ V)).injective
    rw [actualHomSectionPullback_restrict, actualHomSectionPullback_restrict]
    rw [show (s' i).hom = (actualOpenPullbackIsoToOver M N (U i) (s i)).hom from rfl,
      show t'.hom = (actualOpenPullbackIsoToOver M N V t).hom from rfl,
      actualHomSectionPullback_openPullbackIsoToOver, actualHomSectionPullback_openPullbackIsoToOver]
    exact h i
  obtain ⟨ψ, hψ⟩ := actualFramedLineIso_glue_of_denseOpen U V hDense hU a b s' t' hAgree
  refine ⟨ψ, ?_, ?_⟩
  · intro i
    rw [hψ i]
    exact actualHomSectionPullback_openPullbackIsoToOver M N (U i) (s i)
  · rw [← actualHomSectionPullback_over M N V ψ.hom,
      ← actualHomSectionPullback_openPullbackIsoToOver M N V t]
    apply congrArg (actualHomSectionPullback M N V)
    let W : ι → X.Opens := fun i ↦ U i ⊓ V
    have hW : iSup W = V := by
      apply le_antisymm (iSup_le fun _ ↦ inf_le_right)
      intro x hx
      have hxU : x ∈ iSup U := hU.symm ▸ Set.mem_univ x
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxU
      exact Opens.mem_iSup.mpr ⟨i, hi, hx⟩
    let H : TopCat.Sheaf AddCommGrpCat X :=
      ⟨(homSheaf X M N).presheaf, (homSheaf X M N).isSheaf⟩
    apply H.eq_of_locally_eq' W V (fun _ ↦ homOfLE inf_le_right)
    · exact hW.ge
    · intro i
      change restrict X M N (show U i ⊓ V ≤ V from inf_le_right) (ψ.hom.over V) =
        restrict X M N (show U i ⊓ V ≤ V from inf_le_right) t'.hom
      rw [restrict_over, ← restrict_over X ψ.hom (show U i ⊓ V ≤ U i from inf_le_left), hψ i]
      exact hAgree i

end WP.AlgebraicGeometry.MarkedCurves
