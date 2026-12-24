import Papers.WP.Proof.Geometry.ActualLocalizedKernelBetaCoefficients

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace WP.Geometry.IntrinsicConormalMatching
open ActualMarkedCoordinates SmoothParameterChanges SectionConormal
open SectionConormal.Comparison SectionConormal.BaseChange

section Coefficient
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) (d : S) (hd : φ c = d)

include hd in
theorem coefficientMark_square :
    PolynomialKernel.mark S d ≫ PolynomialKernel.curveMap φ =
      PolynomialKernel.baseMap φ ≫ PolynomialKernel.mark R c := by
  subst d
  exact PolynomialKernel.mark_triangle φ c

include hd in
theorem coefficient_beta_frame :
    (Scheme.Modules.pullback (PolynomialKernel.curveMap φ)).map (PolynomialKernel.frame R c).hom ≫
      beta (PolynomialKernel.mark R c) (PolynomialKernel.mark S d)
        (PolynomialKernel.curveMap φ) (PolynomialKernel.baseMap φ)
        (coefficientMark_square φ c d hd) =
    (GlobalConormal.unitPullbackIso (PolynomialKernel.curveMap φ)).hom ≫
      (PolynomialKernel.frame S d).hom := by
  subst d
  exact PolynomialKernel.beta_frame φ c

end Coefficient

@[reassoc] theorem unitPullback_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Scheme.Modules.pullbackComp f g).inv.app (unit Z) ≫
      (Scheme.Modules.pullback f).map (GlobalConormal.unitPullbackIso g).hom ≫
        (GlobalConormal.unitPullbackIso f).hom =
    (GlobalConormal.unitPullbackIso (f ≫ g)).hom := pullbackUnit_comp f g

theorem beta_congr {A C A' C' : Scheme.{0}} (σ : A ⟶ C) (τ : A' ⟶ C')
    {f f' : C' ⟶ C} {g g' : A' ⟶ A} (hf : f = f') (hg : g = g')
    (h : τ ≫ f = g ≫ σ) (h' : τ ≫ f' = g' ≫ σ) :
    (Scheme.Modules.pullbackCongr hf).hom.app (ideal σ) ≫ beta σ τ f' g' h' =
      beta σ τ f g h := by
  subst f'
  subst g'
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp]

section KernelPaths
variable {A₀ C₀ A₁ C₁ A₂ C₂ : Scheme.{0}}
  (σ₀ : A₀ ⟶ C₀) (σ₁ : A₁ ⟶ C₁) (σ₂ : A₂ ⟶ C₂)
  (f₁ : C₁ ⟶ C₀) (g₁ : A₁ ⟶ A₀) (h₁ : σ₁ ≫ f₁ = g₁ ≫ σ₀)
  (f₂ : C₂ ⟶ C₁) (g₂ : A₂ ⟶ A₁) (h₂ : σ₂ ≫ f₂ = g₂ ≫ σ₁)
  (f : C₂ ⟶ C₀) (g : A₂ ⟶ A₀) (hf : f₂ ≫ f₁ = f) (hg : g₂ ≫ g₁ = g)
  (h : σ₂ ≫ f = g ≫ σ₀)

include hg in
theorem kernelPath_comp :
    (Scheme.Modules.pullbackComp f₂ f₁).inv.app (ideal σ₀) ≫
      (Scheme.Modules.pullback f₂).map (beta σ₀ σ₁ f₁ g₁ h₁) ≫
        beta σ₁ σ₂ f₂ g₂ h₂ =
    (Scheme.Modules.pullbackCongr hf).hom.app (ideal σ₀) ≫ beta σ₀ σ₂ f g h :=
  (beta_comp σ₀ σ₁ σ₂ f₁ g₁ h₁ f₂ g₂ h₂).trans (beta_congr σ₀ σ₂ hf hg _ h).symm

variable (e₀ : unit C₁ ≅ (Scheme.Modules.pullback f₁).obj (ideal σ₀))
  (e₁ : unit C₁ ≅ ideal σ₁) (e₂ : unit C₂ ≅ ideal σ₂) (a : Γ(C₂, ⊤))
  (he₀ : e₀.hom ≫ beta σ₀ σ₁ f₁ g₁ h₁ = e₁.hom)
  (he₁ : (Scheme.Modules.pullback f₂).map e₁.hom ≫ beta σ₁ σ₂ f₂ g₂ h₂ =
    (GlobalConormal.unitPullbackIso f₂).hom ≫ Scalars.multiply C₂ a ≫ e₂.hom)

include hg he₀ he₁ in
theorem kernelPath_frame :
    (GlobalConormal.unitPullbackIso f₂).inv ≫ (Scheme.Modules.pullback f₂).map e₀.hom ≫
      (Scheme.Modules.pullbackComp f₂ f₁).hom.app (ideal σ₀) ≫
        (Scheme.Modules.pullbackCongr hf).hom.app (ideal σ₀) ≫ beta σ₀ σ₂ f g h =
    Scalars.multiply C₂ a ≫ e₂.hom := by
  rw [← kernelPath_comp σ₀ σ₁ σ₂ f₁ g₁ h₁ f₂ g₂ h₂ f g hf hg h]
  simp only [Iso.hom_inv_id_app_assoc]
  rw [← Functor.map_comp_assoc, he₀, he₁]
  simp only [Iso.inv_hom_id_assoc]

def kernelFrameIso : unit C₂ ≅ (Scheme.Modules.pullback f).obj (ideal σ₀) :=
  (GlobalConormal.unitPullbackIso f₂).symm ≪≫
    (Scheme.Modules.pullback f₂).mapIso e₀ ≪≫
    (Scheme.Modules.pullbackComp f₂ f₁).app (ideal σ₀) ≪≫
    (Scheme.Modules.pullbackCongr hf).app (ideal σ₀)

include hg he₀ he₁ in
theorem kernelFrameIso_beta :
    (kernelFrameIso σ₀ f₁ f₂ f hf e₀).hom ≫ beta σ₀ σ₂ f g h =
      Scalars.multiply C₂ a ≫ e₂.hom := by
  simpa only [kernelFrameIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.app_hom, Category.assoc] using
    kernelPath_frame σ₀ σ₁ σ₂ f₁ g₁ h₁ f₂ g₂ h₂ f g hf hg h e₀ e₁ e₂ a he₀ he₁

end KernelPaths

theorem iso_of_scaled_frame {X : Scheme.{0}} {M N : X.Modules}
    (e : unit X ≅ M) (d : unit X ≅ N) (b : M ⟶ N) (a : Γ(X, ⊤))
    (h : e.hom ≫ b = Scalars.multiply X a ≫ d.hom) (ha : a = 1) : IsIso b := by
  have he : e.hom ≫ b = d.hom := by
    rw [h, ha, Scalars.multiply_one, Category.id_comp]
  have : IsIso (e.hom ≫ b) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_left e.hom b

theorem scaled_frames_compare {X : Scheme.{0}} {M N : X.Modules}
    (e₀ eᵢ : unit X ≅ M) (d : unit X ≅ N) (b : M ⟶ N)
    (a₀ aᵢ : Γ(X, ⊤)) (h₀ : e₀.hom ≫ b = Scalars.multiply X a₀ ≫ d.hom)
    (hᵢ : eᵢ.hom ≫ b = Scalars.multiply X aᵢ ≫ d.hom) (ha₀ : a₀ = 1) :
    eᵢ.hom = Scalars.multiply X aᵢ ≫ e₀.hom := by
  have := iso_of_scaled_frame (X := X) e₀ d b a₀ h₀ ha₀
  apply (cancel_mono b).mp
  rw [hᵢ, Category.assoc, h₀, ha₀, Scalars.multiply_one, Category.id_comp]

def betaIso_of_frame {X : Scheme.{0}} {M N : X.Modules}
    (e : unit X ≅ M) (d : unit X ≅ N) : M ≅ N := e.symm ≪≫ d

theorem betaIso_of_scaled_frame_hom {X : Scheme.{0}} {M N : X.Modules}
    (e : unit X ≅ M) (d : unit X ≅ N) (b : M ⟶ N) (a : Γ(X, ⊤))
    (h : e.hom ≫ b = Scalars.multiply X a ≫ d.hom) (ha : a = 1) :
    (betaIso_of_frame e d).hom = b := by
  apply (cancel_epi e.hom).mp
  simp only [betaIso_of_frame, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  rw [h, ha, Scalars.multiply_one, Category.id_comp]

variable (K : Type) [Field K]

theorem safeValue_map (i : Fin 3) (r : Fin 4) :
    markedRingMap K i (GlobalConormal.safeValue K r) = safeCoordinate K r := by
  fin_cases r <;> simp [GlobalConormal.safeValue, safeCoordinate]

abbrev aMark (i : Fin 3) (j : Fin 4) :=
  PolynomialKernel.mark (GlobalConormal.MarkedRing K)
    (GlobalConormal.safeValue K (labelPermutation i j))
def coefficientCurve (i : Fin 3) := PolynomialKernel.curveMap (markedRingMap K i)
abbrev coefficientBase (i : Fin 3) := GlobalConormal.commonBaseMap K i

@[reassoc] theorem coefficient_square (i : Fin 3) (j : Fin 4) :
    targetMark K i j ≫ coefficientCurve K i = coefficientBase K i ≫ aMark K i j :=
  coefficientMark_square (markedRingMap K i) (GlobalConormal.safeValue K (labelPermutation i j))
    (safeCoordinate K (labelPermutation i j)) (safeValue_map K i (labelPermutation i j))

abbrev coefficientBeta (i : Fin 3) (j : Fin 4) :=
  beta (aMark K i j) (targetMark K i j) (coefficientCurve K i) (coefficientBase K i)
    (coefficient_square K i j)

theorem coefficientFrame_whole (i : Fin 3) (j : Fin 4) :
    (Scheme.Modules.pullback (coefficientCurve K i)).map
      (PolynomialKernel.frame (GlobalConormal.MarkedRing K)
        (GlobalConormal.safeValue K (labelPermutation i j))).hom ≫ coefficientBeta K i j =
    (GlobalConormal.unitPullbackIso (coefficientCurve K i)).hom ≫
      (PolynomialKernel.frame (B K) (safeCoordinate K (labelPermutation i j))).hom :=
  coefficient_beta_frame (markedRingMap K i) (GlobalConormal.safeValue K (labelPermutation i j))
    (safeCoordinate K (labelPermutation i j)) (safeValue_map K i (labelPermutation i j))

abbrev fullCurveMap (i : Fin 3) (j : Fin 4) := deltaMap K i j ≫ coefficientCurve K i

@[reassoc] theorem fullMark_square (i : Fin 3) (j : Fin 4) :
    sourceMark K j ≫ fullCurveMap K i j = coefficientBase K i ≫ aMark K i j := by
  rw [fullCurveMap, deltaMark_square_assoc, coefficient_square]

abbrev fullBeta (i : Fin 3) (j : Fin 4) :=
  beta (aMark K i j) (sourceMark K j) (fullCurveMap K i j) (coefficientBase K i)
    (fullMark_square K i j)

/-- The true A[X] -> B[X] -> L coefficient path, as an equality of the original canonical maps. -/
theorem fullBeta_comp (i : Fin 3) (j : Fin 4) :
    (Scheme.Modules.pullbackComp (deltaMap K i j) (coefficientCurve K i)).inv.app
        (ideal (aMark K i j)) ≫
      (Scheme.Modules.pullback (deltaMap K i j)).map (coefficientBeta K i j) ≫
        beta (targetMark K i j) (sourceMark K j) (deltaMap K i j) (𝟙 _)
          (deltaMark_square K i j) = fullBeta K i j := by
  simpa only [Category.id_comp] using beta_comp
    (aMark K i j) (targetMark K i j) (sourceMark K j)
    (coefficientCurve K i) (coefficientBase K i) (coefficient_square K i j)
    (deltaMap K i j) (𝟙 _) (deltaMark_square K i j)

theorem fullBeta_frame (i : Fin 3) (j : Fin 4) :
    (Scheme.Modules.pullback (fullCurveMap K i j)).map
      (PolynomialKernel.frame (GlobalConormal.MarkedRing K)
        (GlobalConormal.safeValue K (labelPermutation i j))).hom ≫ fullBeta K i j =
    (GlobalConormal.unitPullbackIso (fullCurveMap K i j)).hom ≫
      Scalars.multiply (LocalCurve K j) (factorSection K i j) ≫ (sourceFrame K j).hom := by
  rw [← fullBeta_comp]
  rw [NatTrans.naturality_assoc]
  rw [Functor.comp_map]
  rw [← Functor.map_comp_assoc, coefficientFrame_whole, Functor.map_comp]
  simp only [Category.assoc]
  rw [beta_frame, unitPullback_comp_assoc]

theorem safeChart_original (r : Fin 4) : safeChart r = ProjectiveMarkedSmoothing.markChart r := by
  fin_cases r <;> rfl

@[reassoc] theorem coefficientCurve_global (i : Fin 3) (j : Fin 4) :
    coefficientCurve K i ≫ GlobalConormal.markedChart K i j =
      curveChart K i (safeChart (labelPermutation i j)) ≫ toGlobal K i := by
  have h := polynomialChart_toOriginal K i (safeChart (labelPermutation i j))
  change curveChart K i (safeChart (labelPermutation i j)) ≫
      Prestable.familyToOriginal K (toMarkedBase K i) =
    coefficientCurve K i ≫ OriginalMarkedCartier.markedPolynomialChart K
      (safeChart (labelPermutation i j)) at h
  have h := congrArg (fun f => f ≫ GlobalFourMarked.localInclusion K i) h.symm
  simpa only [GlobalConormal.markedChart, toGlobal, safeChart_original, Category.assoc] using h

abbrev globalMap (j : Fin 4) := sourceMap K j ≫ toGlobal K 0

@[reassoc] theorem fullCurveMap_global (i : Fin 3) (j : Fin 4) :
    fullCurveMap K i j ≫ GlobalConormal.markedChart K i j = globalMap K j := by
  rw [fullCurveMap, Category.assoc, coefficientCurve_global]
  exact actual_coordinate_ring_to_global K i j

@[reassoc] theorem globalMark_square (j : Fin 4) :
    sourceMark K j ≫ globalMap K j = ThreePatchBase.commonToLine K ≫
      GlobalFourMarked.sectionMap K j := whole_section_global K j

abbrev globalBeta (j : Fin 4) :=
  beta (GlobalFourMarked.sectionMap K j) (sourceMark K j) (globalMap K j)
    (ThreePatchBase.commonToLine K) (globalMark_square K j)

def parentIdealFrame (i : Fin 3) (j : Fin 4) :
    unit (GlobalConormal.SmoothAffine K) ≅
      (Scheme.Modules.pullback (GlobalConormal.markedChart K i j)).obj
        (GlobalConormal.singleIdeal K j) :=
  GlobalConormal.singleIdeal_chartFrame K i j ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback (GlobalConormal.markedChart K i j)).app
      (GlobalConormal.singleIdeal K j)

@[reassoc] theorem originalMark_square (i : Fin 3) (j : Fin 4) :
    aMark K i j ≫ GlobalConormal.markedChart K i j = GlobalConormal.localBase K i ≫
      GlobalFourMarked.sectionMap K j := GlobalConormal.markedChart_section K i j

abbrev originalLocalBeta (i : Fin 3) (j : Fin 4) :=
  beta (GlobalFourMarked.sectionMap K j) (aMark K i j) (GlobalConormal.markedChart K i j)
    (GlobalConormal.localBase K i) (originalMark_square K i j)

theorem aMark_eq_original (i : Fin 3) (j : Fin 4) :
    aMark K i j = GlobalConormal.evalSection K i j := rfl

theorem beta_mark_congr {A C A' C' : Scheme.{0}} (σ : A ⟶ C) {τ τ' : A' ⟶ C'}
    (ht : τ = τ') (f : C' ⟶ C) (g : A' ⟶ A) (h : τ ≫ f = g ≫ σ)
    (h' : τ' ≫ f = g ≫ σ) :
    beta σ τ f g h ≫ (eqToIso (congrArg (fun t => ideal t) ht)).hom =
      beta σ τ' f g h' := by
  subst τ'
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]

/-- The intermediate mark is the OLD evalSection; this retains its literal canonical map. -/
theorem originalLocalBeta_literal (i : Fin 3) (j : Fin 4) :
    originalLocalBeta K i j ≫
      (eqToIso (congrArg (fun t => ideal t) (aMark_eq_original K i j))).hom =
        GlobalConormal.CanonicalCharts.localIdealComparison K i j :=
  beta_mark_congr (GlobalFourMarked.sectionMap K j) (aMark_eq_original K i j)
    (GlobalConormal.markedChart K i j) (GlobalConormal.localBase K i) _ _

theorem parentIdealFrame_whole (i : Fin 3) (j : Fin 4) :
    (parentIdealFrame K i j).hom ≫ originalLocalBeta K i j =
      (PolynomialKernel.frame (GlobalConormal.MarkedRing K)
        (GlobalConormal.safeValue K (labelPermutation i j))).hom := by
  apply (cancel_mono (inclusion (aMark K i j))).mp
  simp only [parentIdealFrame, Iso.trans_hom, Category.assoc, Iso.app_hom]
  rw [openBeta_inclusion]
  apply Scheme.Modules.hom_ext
  intro U
  ext r
  change (chartInclusion (GlobalFourMarked.sectionMap K j) (GlobalConormal.markedChart K i j)).app U
      ((GlobalConormal.singleIdeal_chartFrame K i j).hom.app U r) =
    (inclusion (aMark K i j)).app U
      ((PolynomialKernel.frame (GlobalConormal.MarkedRing K)
        (GlobalConormal.safeValue K (labelPermutation i j))).hom.app U r)
  rw [GlobalConormal.singleIdeal_chartFrame_inclusion, PolynomialKernel.frame_inclusion]
  rfl

/-- The actual two routes from the OLD global kernel have the SAME canonical beta. -/
theorem globalBeta_comp (i : Fin 3) (j : Fin 4) : type_of% (
    kernelPath_comp (GlobalFourMarked.sectionMap K j) (aMark K i j) (sourceMark K j)
    (GlobalConormal.markedChart K i j) (GlobalConormal.localBase K i)
      (originalMark_square K i j)
    (fullCurveMap K i j) (coefficientBase K i) (fullMark_square K i j)
    (globalMap K j) (ThreePatchBase.commonToLine K) (fullCurveMap_global K i j)
    (GlobalConormal.commonBaseMap_triangle K i) (globalMark_square K j)) :=
  kernelPath_comp (GlobalFourMarked.sectionMap K j) (aMark K i j) (sourceMark K j)
    (GlobalConormal.markedChart K i j) (GlobalConormal.localBase K i)
      (originalMark_square K i j)
    (fullCurveMap K i j) (coefficientBase K i) (fullMark_square K i j)
    (globalMap K j) (ThreePatchBase.commonToLine K) (fullCurveMap_global K i j)
    (GlobalConormal.commonBaseMap_triangle K i) (globalMark_square K j)

/-- The unchanged original A-chart frame, on the SAME pulled-back old global ideal. -/
abbrev globalFrame (i : Fin 3) (j : Fin 4) :=
  kernelFrameIso (GlobalFourMarked.sectionMap K j) (GlobalConormal.markedChart K i j)
    (fullCurveMap K i j) (globalMap K j) (fullCurveMap_global K i j) (parentIdealFrame K i j)

theorem globalFrame_beta (i : Fin 3) (j : Fin 4) : type_of% (
    kernelFrameIso_beta (GlobalFourMarked.sectionMap K j) (aMark K i j) (sourceMark K j)
    (GlobalConormal.markedChart K i j) (GlobalConormal.localBase K i)
      (originalMark_square K i j)
    (fullCurveMap K i j) (coefficientBase K i) (fullMark_square K i j)
    (globalMap K j) (ThreePatchBase.commonToLine K) (fullCurveMap_global K i j)
    (GlobalConormal.commonBaseMap_triangle K i) (globalMark_square K j)
    (parentIdealFrame K i j)
    (PolynomialKernel.frame (GlobalConormal.MarkedRing K)
      (GlobalConormal.safeValue K (labelPermutation i j))) (sourceFrame K j)
    (factorSection K i j) (parentIdealFrame_whole K i j) (fullBeta_frame K i j)) :=
  kernelFrameIso_beta (GlobalFourMarked.sectionMap K j) (aMark K i j) (sourceMark K j)
    (GlobalConormal.markedChart K i j) (GlobalConormal.localBase K i)
      (originalMark_square K i j)
    (fullCurveMap K i j) (coefficientBase K i) (fullMark_square K i j)
    (globalMap K j) (ThreePatchBase.commonToLine K) (fullCurveMap_global K i j)
    (GlobalConormal.commonBaseMap_triangle K i) (globalMark_square K j)
    (parentIdealFrame K i j)
    (PolynomialKernel.frame (GlobalConormal.MarkedRing K)
      (GlobalConormal.safeValue K (labelPermutation i j))) (sourceFrame K j)
    (factorSection K i j) (parentIdealFrame_whole K i j) (fullBeta_frame K i j)

theorem factorSection_zero (j : Fin 4) : factorSection K 0 j = 1 :=
  map_one (Scheme.ΓSpecIso (CommRingCat.of (Localized K j))).inv.hom

end WP.Geometry.IntrinsicConormalMatching
