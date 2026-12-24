import Papers.WP.Proof.AlgebraicGeometry.ActualPowerChartPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjFlatBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingGroundPullback

/-! The chart description of an arbitrary affine change of ground for
the grading over the two actual coefficient rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal

namespace WP.AlgebraicGeometry.MarkedCurves

section Regrade

variable {A B σ τ : Type} [CommRing A] [CommRing B] [SetLike σ A] [SetLike τ B]
    [AddSubgroupClass σ A] [AddSubgroupClass τ B]
    (G : ℕ → σ) (H : ℕ → τ) [GradedRing G] [GradedRing H]
    (e : A ≃+* B) (h : ∀ d x, x ∈ G d → e x ∈ H d)

private def regrade : G →+*ᵍ H where
  toRingHom := e.toRingHom
  map_mem := h _ _

private theorem regrade_irrelevant (h' : ∀ d x, x ∈ H d → e.symm x ∈ G d) :
    irrelevant H ≤ (irrelevant G).map (regrade G H e h) := by
  apply toIdeal_le_toIdeal_iff.mp
  rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn x hx
  have ha := Ideal.mem_map_of_mem (regrade G H e h : A →+* B)
    (HomogeneousIdeal.mem_irrelevant_of_mem G hn (h' n x hx))
  change e (e.symm x) ∈ _ at ha
  rwa [e.apply_symm_apply] at ha

end Regrade

section Ground

variable {X : Scheme.{0}} {ι R : Type} [CommRing R]
    (q : X ⟶ Spec (CommRingCat.of R)) (O : ι → X.Opens)
    (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev U := actualAffineSectionRing_grade q O u
private abbrev W := actualZariskiLineSectionRing_grade O u

private def ground : actualAffineSectionRing q O u ≃+* actualZariskiLineSectionRing O u where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private abbrev j := regrade (U q O u) (W O u) (ground q O u) (fun _ _ h => h)
private abbrev k := regrade (W O u) (U q O u) (ground q O u).symm (fun _ _ h => h)

private theorem intoFunctions :
    ActualGradedChartMorphism (j q O u)
      (actualAffineSectionRing_groundProjIso q O u).inv :=
  actualGradedChartMorphism_map (j q O u)
    (regrade_irrelevant (U q O u) (W O u) (ground q O u) (fun _ _ h => h) (fun _ _ h => h))

private theorem intoGround :
    ActualGradedChartMorphism (k q O u)
      (actualAffineSectionRing_groundProjIso q O u).hom :=
  actualGradedChartMorphism_map (k q O u)
    (regrade_irrelevant (W O u) (U q O u) (ground q O u).symm (fun _ _ h => h) (fun _ _ h => h))

end Ground

variable {X Y : Scheme.{0}} {ι R K : Type} [CommRing R] [CommRing K] [Algebra R K]
    (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K))
    (f : Y ⟶ X) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev P (i : ι) := f ⁻¹ᵁ O i

set_option maxHeartbeats 1300000 in
-- Generalize the inherited coefficients before transporting their equality.
/-- The comparison in the two ground gradings is induced on each chart
by one graded homomorphism over the specified affine scalar map. -/
theorem exists_actualAffinePowerChartMorphism
    (H : IsPullback f p q (Spec.algebraMap R K))
    (v : ∀ i j, Γ(Y, P f O i ⊓ P f O j))
    (hv : v = actualZariskiGluedLine_restrictTransition O u f)
    (hu : ∀ i j, IsUnit (u i j)) (hc : actualZariskiLineSectionProj_hasPositiveCover O u)
    (hv' : ∀ i j, IsUnit (v i j)) (hc' : actualZariskiLineSectionProj_hasPositiveCover (P f O) v)
    [IsIso (actualZariskiLineSectionProj_comparison (P f O) v hv' hc')] :
    ∃ φ : U q O u →+*ᵍ U p (P f O) v,
      (∀ r : R, φ (algebraMap R (actualAffineSectionRing q O u) r) =
        algebraMap K (actualAffineSectionRing p (P f O) v) (algebraMap R K r)) ∧
      ActualGradedChartMorphism φ
        ((actualAffineSectionRing_groundProjIso p (P f O) v).hom ≫
          inv (actualZariskiLineSectionProj_comparison (P f O) v hv' hc') ≫ f ≫
          actualZariskiLineSectionProj_comparison O u hu hc ≫
          (actualAffineSectionRing_groundProjIso q O u).inv) := by
  subst v
  let w := actualZariskiGluedLine_restrictTransition O u f
  let a := actualZariskiLineSectionProj_comparison O u hu hc
  let b := actualZariskiLineSectionProj_comparison (P f O) w hv' hc'
  let π := inv b ≫ f ≫ a
  have hπ : b ≫ π = f ≫ a := IsIso.hom_inv_id_assoc b _
  have h := actualGradedChartMorphism_sectionPullback O u f hu hc π hπ
  have hcmap := ((intoFunctions q O u).comp h).comp (intoGround p (P f O) w)
  refine ⟨(k p (P f O) w).comp ((actualZariskiLineSectionRing_gradedPullback O u f).comp
    (j q O u)), ?_, ?_⟩
  · intro r
    let : Algebra R (actualAffineSectionRing p (P f O) w) :=
      ((algebraMap K (actualAffineSectionRing p (P f O) w)).comp (algebraMap R K)).toAlgebra
    exact (actualAffineSectionRing_pullback q O u p f H).commutes r
  · simpa only [π, Category.assoc] using hcmap

section Reframe

variable {M : X.Modules} {N : Y.Modules} {κ : Type}
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (V : κ → Y.Opens)
    (L : ∀ i, N.over (V i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (V i)))
    (b : (Scheme.Modules.pullback f).obj M ≅ N)
    (hO : iSup O = ⊤) (hV : iSup V = ⊤)

private abbrev tr {Z : Scheme.{0}} {E : Z.Modules} {J : Type} (A : J → Z.Opens)
    (B : ∀ i, E.over (A i) ≅ SheafOfModules.unit (Z.ringCatSheaf.over (A i)))
    (i j : J) : Γ(Z, A i ⊓ A j) := actualOpenFrameTransition A B i j

private abbrev unitTr {Z : Scheme.{0}} {E : Z.Modules} {J : Type} (A : J → Z.Opens)
    (B : ∀ i, E.over (A i) ≅ SheafOfModules.unit (Z.ringCatSheaf.over (A i)))
    (i j : J) := (actualOpenFrameTransition A B i j).isUnit

omit [Algebra R K]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1600000 in
-- First compare the actual functions, then change to the two affine grounds.
/-- For independently chosen frames the map on each homogeneous chart
comes from the literal pullback to those frames. -/
theorem exists_actualPowerChartMorphism_arbitraryFrames
    (h₁ : actualZariskiLineSectionProj_hasPositiveCover O (tr O F))
    (h₂ : actualZariskiLineSectionProj_hasPositiveCover V (tr V L))
    [IsIso (actualZariskiLineSectionProj_comparison V (tr V L) (unitTr V L) h₂)] :
    ∃ φ : U q O (tr O F) →+*ᵍ U p V (tr V L),
      (∀ x, φ x = actualRankOneSectionRing_groundPullbackToFrames
        O F V L q p f b hO hV x) ∧
      ActualGradedChartMorphism φ
        ((actualAffineSectionRing_groundProjIso p V (tr V L)).hom ≫
          inv (actualZariskiLineSectionProj_comparison V (tr V L) (unitTr V L) h₂) ≫ f ≫
          actualZariskiLineSectionProj_comparison O (tr O F) (unitTr O F) h₁ ≫
          (actualAffineSectionRing_groundProjIso q O (tr O F)).inv) := by
  let w := actualZariskiGluedLine_restrictTransition O (tr O F) f
  let u' := fun i j => (unitTr O F i j).map (f.app (O i ⊓ O j)).hom
  let hc := actualZariskiLineSectionProj_hasPositiveCover_pullback O (tr O F) f h₁
  let a := actualZariskiLineSectionProj_comparison O (tr O F) (unitTr O F) h₁
  let c := actualZariskiLineSectionProj_comparison V (tr V L) (unitTr V L) h₂
  let a' := actualZariskiLineSectionProj_comparison (P f O) w u' hc
  let e := actualRankOneSectionRing_reframePullback O F V L f b hO hV
  let he := actualRankOneSectionRing_reframePullback_mem_grade O F V L f b hO hV
  let E := projectiveIsoOfDegreeAgreement e he
  have hm : c ≫ E.inv = a' :=
    actualRankOneSectionProj_comparison_reframePullback O F V L f b hO hV hc h₂
  let : IsIso a' := by rw [← hm]; infer_instance
  let π := E.hom ≫ inv c ≫ f ≫ a
  have hπ : a' ≫ π = f ≫ a := by
    unfold π
    rw [← hm, Category.assoc, E.inv_hom_id_assoc, IsIso.hom_inv_id_assoc]
  have h₀ := actualGradedChartMorphism_sectionPullback O (tr O F) f (unitTr O F) h₁ π hπ
  let reframe := regrade (W (P f O) w) (W V (tr V L)) e (fun i x => (he i x).mpr)
  have hReframe : ActualGradedChartMorphism reframe E.inv :=
    actualGradedChartMorphism_map reframe
      (regrade_irrelevant (W (P f O) w) (W V (tr V L)) e (fun i x => (he i x).mpr)
        (fun i y hy => (he i (e.symm y)).mp (by
          change e (e.symm y) ∈ W V (tr V L) i
          rwa [e.apply_symm_apply])))
  have h := (((intoFunctions q O (tr O F)).comp h₀).comp hReframe).comp (intoGround p V (tr V L))
  refine ⟨(k p V (tr V L)).comp (reframe.comp
    ((actualZariskiLineSectionRing_gradedPullback O (tr O F) f).comp (j q O (tr O F)))),
    fun _ => rfl, ?_⟩
  simpa only [π, Category.assoc, Iso.inv_hom_id_assoc] using h

end Reframe

end WP.AlgebraicGeometry.MarkedCurves
