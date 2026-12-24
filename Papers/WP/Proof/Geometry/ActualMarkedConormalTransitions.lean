import Papers.WP.Proof.Geometry.ActualGlobalSectionConormal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct WP.Geometry.ThreePatchBase
namespace WP.Geometry.GlobalConormal
open GlobalFourMarked SectionConormal ProjectiveNodeComponents ThreePatchBase
open OriginalMarkedCartier SmoothParameterChanges
variable (K : Type) [Field K]

/-- Stock pullback of the structure module, with its genuine unit comparison. -/
def unitPullbackIso {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (unit Y) ≅ unit X := by
  let e := asIso (SheafOfModules.pullbackObjUnitToUnit
    (F := Opens.map f.base) f.toRingCatSheafHom)
  exact { hom := e.hom, inv := e.inv, hom_inv_id := e.hom_inv_id, inv_hom_id := e.inv_hom_id }

abbrev MarkedRing := markedBaseRing K
abbrev BaseAffine := Spec (CommRingCat.of (MarkedRing K))
abbrev SmoothAffine := Spec (CommRingCat.of (Polynomial (MarkedRing K)))

def safeValue : Fin 4 → MarkedRing K := ![0, 0, 1, 1]
def localBase (i : Fin 3) : BaseAffine K ⟶ projectiveLine K :=
  (markedBaseIso K).inv ≫ openPatch K i
instance localBase_open (i : Fin 3) : IsOpenImmersion (localBase K i) := by
  dsimp only [localBase]
  infer_instance

def markedChart (i : Fin 3) (j : Fin 4) : SmoothAffine K ⟶ Total K :=
  markedPolynomialChart K (ProjectiveMarkedSmoothing.markChart (labelPermutation i j)) ≫
    localInclusion K i
instance markedChart_open (i : Fin 3) (j : Fin 4) : IsOpenImmersion (markedChart K i j) := by
  dsimp only [markedChart]
  infer_instance

def evalSection (i : Fin 3) (j : Fin 4) : BaseAffine K ⟶ SmoothAffine K :=
  Spec.map (CommRingCat.ofHom (evalRingHom (safeValue K (labelPermutation i j))))

theorem raw_safe_triangle (r : Fin 4) :
    Spec.map (CommRingCat.ofHom (evalRingHom (safeValue K r))) ≫
      markedPolynomialChart K (ProjectiveMarkedSmoothing.markChart r) =
    (markedBaseIso K).inv ≫ ProjectiveMarkedSmoothing.mark K r := by
  fin_cases r
  · exact markedPolynomialChart_zero K false
  · exact markedPolynomialChart_zero K true
  · exact markedPolynomialChart_one K true
  · exact markedPolynomialChart_one K false

@[reassoc] theorem markedChart_section (i : Fin 3) (j : Fin 4) :
    evalSection K i j ≫ markedChart K i j = localBase K i ≫ sectionMap K j := by
  rw [evalSection, markedChart, ← Category.assoc, raw_safe_triangle, Category.assoc,
    ← sectionMap_original]
  rfl

theorem rawMark_isPullback (i : Fin 3) (j : Fin 4) :
    IsPullback (ProjectiveMarkedSmoothing.mark K (labelPermutation i j))
      (openPatch K i) (localInclusion K i) (sectionMap K j) := by
  have h : IsPullback
      (ProjectiveMarkedSmoothing.mark K (labelPermutation i j) ≫
        ProjectiveMarkedSmoothing.structureMorphism K)
      (openPatch K i) (openPatch K i) (sectionMap K j ≫ projection K) := by
    rw [ProjectiveMarkedSmoothing.mark_snd, sectionMap_section]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact h.of_right (sectionMap_original K i j).symm (local_isPullback K i)

theorem markedChart_isPullback (i : Fin 3) (j : Fin 4) :
    IsPullback (evalSection K i j) (localBase K i) (markedChart K i j) (sectionMap K j) := by
  have h : IsPullback (evalSection K i j) (markedBaseIso K).inv
      (markedPolynomialChart K (ProjectiveMarkedSmoothing.markChart (labelPermutation i j)))
      (ProjectiveMarkedSmoothing.mark K (labelPermutation i j)) := by
    exact (IsPullback.of_horiz_isIso_mono
      (show CommSq (markedBaseIso K).inv (evalSection K i j)
        (ProjectiveMarkedSmoothing.mark K (labelPermutation i j))
        (markedPolynomialChart K (ProjectiveMarkedSmoothing.markChart (labelPermutation i j)))
        from ⟨(raw_safe_triangle K (labelPermutation i j)).symm⟩)).flip
  exact h.paste_vert (rawMark_isPullback K i j)

theorem singleIdeal_chartData (i : Fin 3) (j : Fin 4) :
    (sectionMap K j).ker.comap (markedChart K i j) = (evalSection K i j).ker :=
  kernel_comap_of_isPullback _ _ _ _ (markedChart_isPullback K i j)

def idealEquation (i : Fin 3) (j : Fin 4) : Γ(SmoothAffine K, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (MarkedRing K)))).inv
    (X - C (safeValue K (labelPermutation i j)))

theorem singleIdeal_principal (i : Fin 3) (j : Fin 4) :
    ((sectionMap K j).ker.comap (markedChart K i j)).ideal
      ⟨⊤, isAffineOpen_top (SmoothAffine K)⟩ = Ideal.span {idealEquation K i j} := by
  rw [singleIdeal_chartData, evalSection, specMap_kernel_top]
  change (RingHom.ker (evalRingHom (safeValue K (labelPermutation i j)))).comap
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (MarkedRing K)))).hom.hom = _
  rw [ker_evalRingHom]
  exact span_comap_equiv
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (MarkedRing K)))).commRingCatIsoToRingEquiv _

theorem idealEquation_regular (i : Fin 3) (j : Fin 4) : IsRegular (idealEquation K i j) := by
  apply regular_of_injective
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (MarkedRing K)))).hom.hom
    (ConcreteCategory.bijective_of_isIso _).1
  change IsRegular ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial (MarkedRing K)))).hom
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial (MarkedRing K)))).inv _))
  rw [Iso.inv_hom_id_apply]
  exact (monic_X_sub_C _).isRegular

/-- A true principal frame of the intrinsic SINGLE-section kernel on its actual smooth chart. -/
def singleIdeal_chartFrame (i : Fin 3) (j : Fin 4) :
    unit (SmoothAffine K) ≅ chartIdeal (sectionMap K j) (markedChart K i j) :=
  principalChartKernelIso (sectionMap K j) (markedChart K i j) (idealEquation K i j)
    (singleIdeal_principal K i j) (idealEquation_regular K i j)

/-- Its entire inclusion is multiplication by the real section equation, on every open. -/
theorem singleIdeal_chartFrame_inclusion (i : Fin 3) (j : Fin 4)
    (U : (SmoothAffine K).Opens) (r : Γ(SmoothAffine K, U)) :
    (chartInclusion (sectionMap K j) (markedChart K i j)).app U
      ((singleIdeal_chartFrame K i j).hom.app U r) =
        r * (SmoothAffine K).presheaf.map (homOfLE le_top).op (idealEquation K i j) :=
  principalChartKernelMap_inclusion (sectionMap K j) (markedChart K i j) (idealEquation K i j)
    (singleIdeal_principal K i j) U r

/-- Actual pullback of the intrinsic candidate, factored through the original chart. -/
def psi_chartFrame (i : Fin 3) (j : Fin 4) :
    (Scheme.Modules.pullback (localBase K i)).obj (psiCandidate K j) ≅ unit (BaseAffine K) :=
  (Scheme.Modules.pullbackComp (localBase K i) (sectionMap K j)).app (singleIdeal K j) ≪≫
    (Scheme.Modules.pullbackCongr (markedChart_section K i j).symm).app (singleIdeal K j) ≪≫
    ((Scheme.Modules.pullbackComp (evalSection K i j) (markedChart K i j)).app
      (singleIdeal K j)).symm ≪≫
    (Scheme.Modules.pullback (evalSection K i j)).mapIso
      (((Scheme.Modules.restrictFunctorIsoPullback (markedChart K i j)).app
        (singleIdeal K j)).symm ≪≫ (singleIdeal_chartFrame K i j).symm) ≪≫
    unitPullbackIso (evalSection K i j)

end WP.Geometry.GlobalConormal
