import Papers.WP.Proof.AlgebraicGeometry.ActualRationalComponentSections
import Papers.WP.Proof.AlgebraicGeometry.ActualSchemeModuleAdditiveExact
import Papers.WP.Proof.AlgebraicGeometry.ActualStructuralCohomologyExact
import Papers.WP.Proof.AlgebraicGeometry.ActualStructuralPushforwardGlobalSections

/-! Different actual component constants have independent defect germs,
after fixing one component constant to zero at each genuine overlap. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry WP.Geometry.ComponentStability WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} {n : ℕ}
  {q : X ⟶ Spec (CommRingCat.of K)}
  {s : Fin n → (Spec (CommRingCat.of K) ⟶ X)} (hStable : RationalComponentStable q s)

local notation "C" => IrreducibleComponent X
local notation "N" => ↥(irreducibleComponentOverlap X)
local notation "Y" => rationalComponentCoproduct X K
local notation "f" => actualRationalComponentCoproductMap hStable
local notation "P" => actualRationalComponentPushforward hStable
local notation "D" => actualRationalComponentDefect hStable
local notation "G" => groundModuleSheafFunctor q

private def excessComponentCoefficients (x : N) :
    (actualOverlapExtraBranches X x → K) →ₗ[K] (C → K) := by
  classical
  let extend (c : actualOverlapExtraBranches X x → K) (Z : C) :=
    if h : x.val ∈ Z.val then
      if hne : (⟨Z,h⟩ : actualOverlapBranches X x) ≠ actualOverlapAnchor X x then
        c ⟨⟨Z,h⟩,hne⟩
      else 0
    else 0
  refine { toFun := extend, map_add' := ?_, map_smul' := ?_ }
  · intro a b
    funext Z
    by_cases h : x.val ∈ Z.val
    · by_cases he : (⟨Z,h⟩ : actualOverlapBranches X x) = actualOverlapAnchor X x <;>
        simp [extend,h,he]
    · simp [extend,h]
  · intro r c
    funext Z
    by_cases h : x.val ∈ Z.val
    · by_cases he : (⟨Z,h⟩ : actualOverlapBranches X x) = actualOverlapAnchor X x <;>
        simp [extend,h,he]
    · simp [extend,h]

private theorem excessComponentCoefficients_anchor (x : N)
    (b : actualOverlapExtraBranches X x → K) :
    excessComponentCoefficients x b (actualOverlapAnchor X x).val = 0 := by
  classical
  simp [excessComponentCoefficients,(actualOverlapAnchor X x).property]

private theorem excessComponentCoefficients_extra (x : N)
    (b : actualOverlapExtraBranches X x → K) (i : actualOverlapExtraBranches X x) :
    excessComponentCoefficients x b i.val.val = b i := by
  classical
  simp [excessComponentCoefficients,i.val.property,i.property]

/-- Assign one independent ground-field constant to each of the actual
components in the actual global pushforward sections. -/
def originalPushforwardConstantsEquiv :
    (C → K) ≃ₗ[K] ((G).obj P).presheaf.obj (op ⊤) :=
  letI := GroundSections.groundAlgebra ((f) ≫ q)
  (rationalComponentGlobalConstantsEquiv hStable).symm.toLinearEquiv.trans
    (structuralPushforwardGlobalSectionsLinearEquiv (f) q).symm

private abbrev originalPushforwardConstants : (C → K) →ₗ[K] ((G).obj P).presheaf.obj (op ⊤) :=
  (originalPushforwardConstantsEquiv hStable).toLinearMap

private theorem originalPushforwardConstantsEquiv_one :
    originalPushforwardConstantsEquiv hStable (1 : C → K) = (1 : Γ(Y, (f) ⁻¹ᵁ ⊤)) := by
  let := GroundSections.groundAlgebra ((f) ≫ q)
  change (structuralPushforwardGlobalSectionsLinearEquiv (f) q).symm
    ((rationalComponentGlobalConstantsEquiv hStable).symm (1 : C → K)) = _
  rw [map_one, structuralPushforwardGlobalSectionsLinearEquiv_symm_one]

private theorem originalPushforwardConstants_restrict (b : C → K) (Z : C) :
    (Sigma.ι (fun _ : C => projectiveLine K) Z).appTop
      (structuralPushforwardGlobalSectionsLinearEquiv (f) q
        (originalPushforwardConstants hStable b)) =
      GroundSections.constants (lineStructureMorphism K) (b Z) := by
  let := GroundSections.groundAlgebra ((f) ≫ q)
  let := GroundSections.groundAlgebra (lineStructureMorphism K)
  let e := rationalComponentGlobalConstantsEquiv hStable
  let eK := GroundSections.constantsEquiv (lineStructureMorphism K)
    (ProjectiveLineSections.constants_bijective K)
  let i := Sigma.ι (fun _ : C => projectiveLine K) Z
  have h : eK.symm (i.appTop (e.symm b)) = b Z :=
    congr_fun (e.apply_symm_apply b) Z
  change i.appTop (structuralPushforwardGlobalSectionsLinearEquiv (f) q
    ((structuralPushforwardGlobalSectionsLinearEquiv (f) q).symm (e.symm b))) = eK (b Z)
  rw [LinearEquiv.apply_symm_apply, ← h, eK.apply_symm_apply]

private def πDefectAb :
    (structuralPushforwardAdditivePresheaf (f)) ⟶ (Scheme.Modules.toPresheaf X).obj D :=
  (Scheme.Modules.toPresheaf X).map (cokernel.π (actualRationalComponentUnit hStable))

private theorem defectStalk_addExact [IsReduced X] [Finite C] (x : ↥X) :
    Function.Exact
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
        (structuralPushforwardAdditiveUnit (f)))
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (πDefectAb hStable)) := by
  let S := schemeModuleUnderlyingAbComplex (actualRationalComponentComplex hStable)
  have hS : S.ShortExact :=
    shortExact_schemeModuleUnderlyingAb _ (actual_rationalComponentComplex_shortExact hStable)
  have h := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS.exact x
  exact (ShortComplex.ab_exact_iff_function_exact _).mp h

def actualRationalComponentDefectGlobalConstants :
    (C → K) →ₗ[K] ((G).obj D).presheaf.obj (op ⊤) :=
  ((((G).map (cokernel.π (actualRationalComponentUnit hStable))).hom.app (op ⊤)).hom).comp
    (originalPushforwardConstants hStable)

theorem actualRationalComponentDefectGlobalConstants_one [IsReduced X] [Finite C] :
    actualRationalComponentDefectGlobalConstants hStable (1 : C → K) = 0 := by
  let S := schemeModuleUnderlyingAbComplex (actualRationalComponentComplex hStable)
  have hS : S.ShortExact :=
    shortExact_schemeModuleUnderlyingAb _ (actual_rationalComponentComplex_shortExact hStable)
  have hExact := WP.AlgebraicGeometry.ProjectiveH1.actualStructuralCohomology_globalSections_exact
    S.f S.g S.zero hS
  let z := originalPushforwardConstantsEquiv hStable (1 : C → K)
  have hz : z = (1 : Γ(Y, (f) ⁻¹ᵁ ⊤)) := originalPushforwardConstantsEquiv_one hStable
  have hOne : S.f.hom.app (op ⊤) (1 : Γ(X, ⊤)) = z := by
    change ((f).app ⊤).hom 1 = z
    rw [map_one, hz]
  exact (hExact z).mpr ⟨(1 : Γ(X, ⊤)),hOne⟩

theorem actualRationalComponentDefectGlobalConstants_surjective [IsReduced X] [Finite C]
    (h : WP.Geometry.Prestable.PrestableFieldFibre q 0) :
    Function.Surjective (actualRationalComponentDefectGlobalConstants hStable) := by
  let S := schemeModuleUnderlyingAbComplex (actualRationalComponentComplex hStable)
  have hS : S.ShortExact :=
    shortExact_schemeModuleUnderlyingAb _ (actual_rationalComponentComplex_shortExact hStable)
  have hπ := WP.AlgebraicGeometry.ProjectiveH1.actualGenusZero_globalSections_surjective
    S.f S.g S.zero hS q h
  exact hπ.comp (originalPushforwardConstantsEquiv hStable).surjective

def actualRationalComponentExtraBranchGerm (x : N) :
    (actualOverlapExtraBranches X x → K) →ₗ[K] ((G).obj D).presheaf.stalk x.val :=
  (((G).obj D).presheaf.Γgerm x.val).hom.comp ((actualRationalComponentDefectGlobalConstants
    hStable).comp (excessComponentCoefficients x))

private theorem structuralBaseResidue_readout
    {x : ↥X} (y : ↥Y) (hy : (f) y = x)
    (r : (structuralAdditivePresheaf X).stalk x)
    (b : ((structuralPushforwardAdditivePresheaf (f)).obj (op ⊤)))
    (hr : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      (structuralPushforwardAdditiveUnit (f))) r =
        (structuralPushforwardAdditivePresheaf (f)).Γgerm x b) :
    (Y).Γevaluation y (structuralPushforwardGlobalSectionsLinearEquiv (f) q b) =
      ((X.residueFieldCongr hy.symm).hom ≫ (f).residueFieldMap y)
        (X.residue x ((structuralAdditiveStalkIso X x).inv r)) := by
  subst x
  have h := congrArg (structuralPushforwardResidue (f) y) hr
  rw [structuralPushforwardResidue_globalSection] at h
  change (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} ((f) y)).map
    (structuralPushforwardAdditiveUnit (f))) ≫ structuralPushforwardResidue (f) y) r =
      (Y).Γevaluation y b at h
  rw [structuralPushforwardResidue_stalkMap_unit] at h
  simp only [Scheme.residueFieldCongr_refl, Iso.refl_hom, Category.id_comp]
  change (Y).Γevaluation y b =
    (f).residueFieldMap y (X.residue ((f) y) ((structuralAdditiveStalkIso X ((f) y)).inv r))
  exact h.symm

/-- Independent original residue differences survive in the actual
linear defect stalk at each original intersection. -/
theorem actualRationalComponentExtraBranchGerm_injective [IsReduced X] [Finite C] (x : N) :
    Function.Injective (actualRationalComponentExtraBranchGerm hStable x) := by
  apply (LinearMap.ker_eq_bot.mp ?_)
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  let b := excessComponentCoefficients x c
  let z := originalPushforwardConstants hStable b
  let e := groundModuleStalkUnderlyingIso q D x.val
  have hZero : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x.val).map
      (πDefectAb hStable)) ((structuralPushforwardAdditivePresheaf (f)).Γgerm x.val z) = 0 := by
    have h := congrArg e.hom hc
    change e.hom (((G).obj D).presheaf.Γgerm x.val
      ((((G).map (cokernel.π (actualRationalComponentUnit hStable))).hom.app (op ⊤)) z)) =
      e.hom 0 at h
    rw [map_zero] at h
    let v := (πDefectAb hStable).app (op ⊤) z
    change ((forget₂ (ModuleCat K) AddCommGrpCat.{0}).map
      (((G).obj D).presheaf.germ ⊤ x.val trivial) ≫
        (groundModuleStalkUnderlyingIso q D x.val).hom) v = 0 at h
    rw [groundModuleStalkUnderlyingIso_germ] at h
    let z' : (structuralPushforwardAdditivePresheaf (f)).obj (op ⊤) := z
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x.val).map
      (πDefectAb hStable) ((structuralPushforwardAdditivePresheaf (f)).germ ⊤ x.val
        trivial z') = 0
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x.val trivial
      (πDefectAb hStable) z').trans h
  obtain ⟨r,hr⟩ := (defectStalk_addExact hStable x.val _).mp hZero
  let r₀ := X.residue x.val ((structuralAdditiveStalkIso X x.val).inv r)
  have hRead (A : actualOverlapBranches X x) (a : ↥(projectiveLine K))
      (ha : actualRationalComponentMap hStable A.val a = x.val) :
      ∃ φ : X.residueField x.val ⟶ (projectiveLine K).residueField a,
        (projectiveLine K).Γevaluation a
          (GroundSections.constants (lineStructureMorphism K) (b A.val)) = φ r₀ := by
    let i := Sigma.ι (fun _ : C => projectiveLine K) A.val
    have hi : (f) (i a) = x.val := by
      rw [← Scheme.Hom.comp_apply, actualRationalComponentCoproductMap_inclusion]
      exact ha
    refine ⟨(X.residueFieldCongr hi.symm).hom ≫ (f).residueFieldMap (i a) ≫
      i.residueFieldMap a,?_⟩
    have h := structuralBaseResidue_readout hStable (i a) hi r z hr
    have hn := Scheme.Γevaluation_naturality_apply i a
      (structuralPushforwardGlobalSectionsLinearEquiv (f) q z)
    rw [originalPushforwardConstants_restrict hStable b A.val] at hn
    rw [← hn,h]
    rfl
  let A := actualOverlapAnchor X x
  obtain ⟨a,ha⟩ : x.val ∈ Set.range (actualRationalComponentMap hStable A.val) :=
    (actualRationalComponentMap_range hStable A.val).symm ▸ A.property
  obtain ⟨φ,hAnchor⟩ := hRead A a ha
  rw [show b A.val = 0 from excessComponentCoefficients_anchor x c, map_zero, map_zero] at hAnchor
  have hBase : r₀ = 0 := by
    apply φ.hom.injective
    change φ r₀ = φ 0
    rw [map_zero]
    exact hAnchor.symm
  funext i
  obtain ⟨a,ha⟩ : x.val ∈ Set.range (actualRationalComponentMap hStable i.val.val) :=
    (actualRationalComponentMap_range hStable i.val.val).symm ▸ i.val.property
  obtain ⟨φ,h⟩ := hRead i.val a ha
  rw [hBase,map_zero,show b i.val.val = c i from excessComponentCoefficients_extra x c i] at h
  apply RingHom.injective ((GroundSections.constants (lineStructureMorphism K) ≫
    (projectiveLine K).Γevaluation a).hom)
  change (projectiveLine K).Γevaluation a (GroundSections.constants (lineStructureMorphism K)
    (c i)) = (projectiveLine K).Γevaluation a (GroundSections.constants (lineStructureMorphism K) 0)
  rw [map_zero,map_zero]
  exact h

end WP.AlgebraicGeometry.MarkedCurves
