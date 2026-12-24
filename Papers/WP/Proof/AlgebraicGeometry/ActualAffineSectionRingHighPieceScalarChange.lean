import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionRingGroundAlgebra
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePowerFlatSections
import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualGradedProjIsoHighPieces

/-! Arbitrary coefficient change on the actual canonical section Proj is controlled by
the original universal high-power section maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Graded Opposite TopologicalSpace
open scoped DirectSum TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

section Grade

variable {R : Type} [CommRing R] {X : Scheme.{0}} {ι : Type}
    (q : X ⟶ Spec (CommRingCat.of R)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private def powerGradeIso (d : ℕ) :
    actualAffinePowerSections q O u d ≃ₗ[R] actualAffineSectionRing_grade q O u d := by
  let i := actualAffineSectionRing_gradeInclusion q O u d
  have hi : Function.Injective i :=
    DirectSum.of_injective (β := actualZariskiLinePowerSections O u) d
  have he : actualAffineSectionRing_grade q O u d = LinearMap.range i :=
    actualAffineSectionRing_grade_eq_range q O u d
  let f := i.codRestrict (actualAffineSectionRing_grade q O u d) (fun x => by
    rw [he]
    exact ⟨x, rfl⟩)
  refine LinearEquiv.ofBijective f ⟨fun x y h => hi (congrArg Subtype.val h), ?_⟩
  intro z
  have hz : z.val ∈ LinearMap.range i := he ▸ z.property
  obtain ⟨x, hx⟩ := hz
  exact ⟨x, Subtype.ext hx⟩

private theorem powerGradeIso_coe (d : ℕ) (x : actualAffinePowerSections q O u d) :
    ((powerGradeIso q O u d x : actualAffineSectionRing_grade q O u d) :
      actualAffineSectionRing q O u) = actualAffineSectionRing_gradeInclusion q O u d x := rfl

end Grade

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K)) (a : Y ⟶ X)
    (H : IsPullback a p q (Spec.algebraMap R K))
    {M : X.Modules} {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev V (i : ι) := a ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O (u O F) a
private abbrev G := actualAffineSectionRing_grade q O (u O F)
private abbrev G' := actualAffineSectionRing_grade p (V a O) (v a O F)
private abbrev N (d : ℕ) := actualZariskiGluedLine O (fun i j => u O F i j ^ d)
private abbrev N' (d : ℕ) := actualZariskiGluedLine (V a O) (fun i j => v a O F i j ^ d)

private abbrev tensorSections (hO : iSup O = ⊤) (d : ℕ) :=
  actualGroundPullbackSectionTensor q p a H.w (N O F d) (N' a O F d)
    (actualZariskiLinePower_pullbackIso O F a hO d).hom ⊤

private theorem tensorSections_tmul (hO : iSup O = ⊤) (d : ℕ)
    (b : K) (s : actualAffinePowerSections q O (u O F) d) :
    tensorSections q p a H O F hO d (b ⊗ₜ[R] s) =
      b • (show actualAffinePowerSections p (V a O) (v a O F) d from
        actualZariskiLinePowerSections_pullback O (u O F) a d s) := by
  unfold tensorSections
  rw [actualGroundPullbackSectionTensor_tmul]
  apply congrArg (b • ·)
  apply Subtype.ext
  funext i
  exact actualZariskiLinePower_pullbackIso_adjoint_coefficient O F a hO d s i

private theorem tensorMap_grade_tmul (hO : iSup O = ⊤) (d : ℕ)
    (b : K) (s : actualAffinePowerSections q O (u O F) d) :
    actualAffineSectionRing_tensorMap q O (u O F) p a H
        (b ⊗ₜ[R] actualAffineSectionRing_gradeInclusion q O (u O F) d s) =
      actualAffineSectionRing_gradeInclusion p (V a O) (v a O F) d
        (tensorSections q p a H O F hO d (b ⊗ₜ[R] s)) := by
  rw [actualAffineSectionRing_tensorMap_tmul, tensorSections_tmul, map_smul]
  exact congrArg (b • ·) (actualZariskiLineSectionRing_pullback_of O (u O F) a d s)

/-- The original tensor map preserves the actual homogeneous components for any affine ground. -/
def actualAffineSectionRing_gradedTensorMap (hO : iSup O = ⊤) :
    (fun d => (G q O F d).baseChange K) →+*ᵍ G' p a O F where
  toRingHom := (actualAffineSectionRing_tensorMap q O (u O F) p a H).toRingHom
  map_mem := by
    intro d x hx
    rw [Submodule.baseChange_eq_span] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      have hA : G q O F d =
          LinearMap.range (actualAffineSectionRing_gradeInclusion q O (u O F) d) :=
        actualAffineSectionRing_grade_eq_range q O (u O F) d
      rw [hA] at hz
      obtain ⟨s, rfl⟩ := hz
      change actualAffineSectionRing_tensorMap q O (u O F) p a H
        ((1 : K) ⊗ₜ[R] actualAffineSectionRing_gradeInclusion q O (u O F) d s) ∈ G' p a O F d
      have hB : G' p a O F d =
          LinearMap.range (actualAffineSectionRing_gradeInclusion p (V a O) (v a O F) d) :=
        actualAffineSectionRing_grade_eq_range p (V a O) (v a O F) d
      rw [tensorMap_grade_tmul q p a H O F hO, hB]
      exact ⟨_, rfl⟩
    | zero => simpa only [map_zero] using (G' p a O F d).zero_mem
    | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
    | smul b x _ hx =>
      change actualAffineSectionRing_tensorMap q O (u O F) p a H (b • x) ∈ G' p a O F d
      rw [map_smul]
      exact Submodule.smul_mem _ _ hx

set_option maxHeartbeats 4500000 in
-- The two grade identifications come from their literal inclusions into the direct sums.
/-- The actual graded tensor map is bijective in a given degree whenever the original
power section map is universal in that degree. -/
theorem actualAffineSectionRing_gradedTensorMap_grade_bijective (hO : iSup O = ⊤) (d : ℕ)
    (h : Function.Bijective (tensorSections q p a H O F hO d)) :
    Function.Bijective (fun x : (G q O F d).baseChange K =>
      (⟨actualAffineSectionRing_gradedTensorMap q p a H O F hO x,
        (actualAffineSectionRing_gradedTensorMap q p a H O F hO).map_mem x.property⟩ :
        G' p a O F d)) := by
  let E := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K)
      (powerGradeIso q O (u O F) d) ≪≫ₗ gradedProjScalarComponent (G q O F) d
  let E' := powerGradeIso p (V a O) (v a O F) d
  let t := actualAffineSectionRing_tensorMap q O (u O F) p a H
  let T := tensorSections q p a H O F hO d
  let f := actualAffineSectionRing_gradedTensorMap q p a H O F hO
  let f₀ (x : (G q O F d).baseChange K) : G' p a O F d := ⟨f x, f.map_mem x.property⟩
  have ht (z : K ⊗[R] actualAffinePowerSections q O (u O F) d) :
      t (E z).val = (E' (T z)).val := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
    | tmul b s =>
      have hE : (E (b ⊗ₜ[R] s)).val = b ⊗ₜ[R]
          actualAffineSectionRing_gradeInclusion q O (u O F) d s := by
        dsimp only [E]
        rw [LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
          gradedProjScalarComponent_tmul, LinearEquiv.refl_apply, powerGradeIso_coe]
        change b • ((1 : K) ⊗ₜ[R] actualAffineSectionRing_gradeInclusion q O (u O F) d s) = _
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hE]
      simpa only [t, E', T, powerGradeIso_coe] using tensorMap_grade_tmul q p a H O F hO d b s
  have hComp : f₀ ∘ E = E' ∘ T := by
    funext z
    exact Subtype.ext (ht z)
  exact (Function.Bijective.of_comp_iff f₀ E.bijective).mp
    (hComp.symm ▸ E'.bijective.comp h)

/-- If the actual higher sections commute with a scalar extension, the literal section
Proj of the regraded original curve is the pullback of the original section Proj. -/
def actualAffineSectionProjIsoOfHighPieceScalarChange (hO : iSup O = ⊤) (n : ℕ)
    (h : ∀ d, n ≤ d → Function.Bijective (tensorSections q p a H O F hO d)) :
    Proj (G' p a O F) ≅
      pullback (gradedProjToCoefficients (G q O F)) (Spec.algebraMap R K) := by
  let T := actualAffineSectionRing_gradedTensorMap q p a H O F hO
  have hPieces (d : ℕ) (hd : n ≤ d) :=
    actualAffineSectionRing_gradedTensorMap_grade_bijective q p a H O F hO d (h d hd)
  let j := gradedProjMapOfHighPieces T n (fun d hd => (hPieces d hd).2)
  let _ : IsIso j := gradedProjMapOfHighPieces_isIso T n hPieces
  exact asIso j ≪≫ (gradedProjScalarChange_isPullback_allDegrees (G q O F)).isoPullback

set_option maxRecDepth 4100 in
set_option maxHeartbeats 4900000 in
-- Track the coefficient map through the full scalar-extension pullback and the high-piece map.
/-- The literal high-section base-change isomorphism retains the new affine projection. -/
theorem actualAffineSectionProjIsoOfHighPieceScalarChange_toBase (hO : iSup O = ⊤) (n : ℕ)
    (h : ∀ d, n ≤ d → Function.Bijective (tensorSections q p a H O F hO d)) :
    (actualAffineSectionProjIsoOfHighPieceScalarChange q p a H O F hO n h).hom ≫
        pullback.snd (gradedProjToCoefficients (G q O F)) (Spec.algebraMap R K) =
      gradedProjToCoefficients (G' p a O F) := by
  let T := actualAffineSectionRing_gradedTensorMap q p a H O F hO
  have hPieces (d : ℕ) (hd : n ≤ d) :=
    actualAffineSectionRing_gradedTensorMap_grade_bijective q p a H O F hO d (h d hd)
  unfold actualAffineSectionProjIsoOfHighPieceScalarChange
  rw [Iso.trans_hom, Category.assoc, IsPullback.isoPullback_hom_snd]
  change gradedProjMapOfHighPieces T n (fun d hd => (hPieces d hd).2) ≫
    gradedProjToCoefficients (fun d => (G q O F d).baseChange K) =
    gradedProjToCoefficients (G' p a O F)
  unfold gradedProjToCoefficients
  rw [← Category.assoc, gradedProjMapOfHighPieces_toSpecZero T n hPieces,
    Category.assoc, ← Spec.map_comp]
  apply congrArg (Proj.toSpecZero (G' p a O F) ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  apply Subtype.ext
  exact (actualAffineSectionRing_tensorMap q O (u O F) p a H).commutes s

end WP.AlgebraicGeometry.MarkedCurves
