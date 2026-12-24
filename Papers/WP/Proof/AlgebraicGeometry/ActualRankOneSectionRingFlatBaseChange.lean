import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionRingGroundAlgebra

/-! The entire section algebra of a true rank-one frame system commutes
with flat affine base change, using the original multiplication. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped DirectSum TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
  (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  {M : X.Modules} {ι : Type} (O : ι → X.Opens)
  (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev O' (i : ι) := g ⁻¹ᵁ O i
private abbrev u' (i j : ι) : Γ(Y, O' (g := g) O i ⊓ O' (g := g) O j) :=
  actualZariskiGluedLine_restrictTransition O (u O F) g i j

private abbrev A := actualAffineSectionRing q O (u O F)
private abbrev B := actualAffineSectionRing p (O' (g := g) O) (u' (g := g) O F)

private abbrev Grade (d : ℕ) : Type := actualAffinePowerSections q O (u O F) d
private abbrev Grade' (d : ℕ) : Type :=
  actualAffinePowerSections p (O' (g := g) O) (u' (g := g) O F) d

variable [Module.Flat R K] [QuasiCompact q] [IsSeparated q]

private def sourceSum :
    (K ⊗[R] ⨁ d : ℕ, Grade (q := q) O F d) ≃ₗ[K] K ⊗[R] A (q := q) O F :=
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K)
    (actualAffineSectionRing_directSumEquiv q O (u O F))

private def targetSum (cover : iSup O = ⊤) :
    (K ⊗[R] ⨁ d : ℕ, Grade (q := q) O F d) ≃ₗ[K] B (p := p) (g := g) O F :=
  actualRankOneSectionSumFlatEquiv H O F cover ≪≫ₗ
    actualAffineSectionRing_directSumEquiv p (O' (g := g) O) (u' (g := g) O F)

private theorem map_on_grade (cover : iSup O = ⊤) (b : K) (d : ℕ) (a : Grade (q := q) O F d) :
    actualAffineSectionRing_tensorMap q O (u O F) p g H
        (sourceSum (q := q) (K := K) O F
          (b ⊗ₜ[R] DirectSum.lof R ℕ (Grade (q := q) O F) d a)) =
      targetSum H O F cover (b ⊗ₜ[R] DirectSum.lof R ℕ (Grade (q := q) O F) d a) := by
  let v := actualZariskiLinePowerSections_pullback O (u O F) g d a
  let w : B (p := p) (g := g) O F :=
    DirectSum.of (actualZariskiLinePowerSections (O' (g := g) O) (u' (g := g) O F)) d v
  calc
    _ = b • w := by
      change actualAffineSectionRing_tensorMap q O (u O F) p g H
        (b ⊗ₜ[R] actualAffineSectionRing_directSumEquiv q O (u O F)
          (DirectSum.lof R ℕ (Grade (q := q) O F) d a)) = _
      rw [actualAffineSectionRing_directSumEquiv_of, actualAffineSectionRing_tensorMap_tmul]
      exact congrArg (fun z : B (p := p) (g := g) O F => b • z)
        (actualZariskiLineSectionRing_pullback_of O (u O F) g d a)
    _ = _ := by
      unfold targetSum
      rw [LinearEquiv.trans_apply, actualRankOneSectionSumFlatEquiv_tmul,
        actualRankOnePowerFlatSectionEquiv_tmul]
      let e := actualAffineSectionRing_directSumEquiv p (O' (g := g) O) (u' (g := g) O F)
      change b • w =
        e (DirectSum.lof K ℕ (Grade' (p := p) (g := g) O F) d
          (b • (show Grade' (p := p) (g := g) O F d from v)))
      rw [map_smul, map_smul, actualAffineSectionRing_directSumEquiv_of]

private theorem actual_map_agrees (cover : iSup O = ⊤) :
    (actualAffineSectionRing_tensorMap q O (u O F) p g H).toLinearMap.comp
      (sourceSum (q := q) (K := K) O F).toLinearMap =
    (targetSum H O F cover).toLinearMap := by
  let l := (actualAffineSectionRing_tensorMap q O (u O F) p g H).toLinearMap.comp
    (sourceSum (q := q) (K := K) O F).toLinearMap
  let r := (targetSum H O F cover).toLinearMap
  apply LinearMap.ext
  intro z
  change l z = r z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b t =>
    induction t using DirectSum.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | of d a =>
      rw [← DirectSum.lof_eq_of R]
      exact map_on_grade H O F cover b d a

/-- The actual ring of all powers, with its original multiplication and
base algebra, commutes with an actual flat affine base change. -/
def actualRankOneSectionRingFlatBaseChangeEquiv (cover : iSup O = ⊤) :
    (K ⊗[R] A (q := q) O F) ≃ₐ[K] B (p := p) (g := g) O F := by
  refine AlgEquiv.ofBijective (actualAffineSectionRing_tensorMap q O (u O F) p g H) ?_
  let e := sourceSum (q := q) (K := K) O F
  have h : (actualAffineSectionRing_tensorMap q O (u O F) p g H).toFun ∘ e =
      targetSum H O F cover := by
    funext x
    exact LinearMap.congr_fun (actual_map_agrees H O F cover) x
  exact (Function.Bijective.of_comp_iff
    (actualAffineSectionRing_tensorMap q O (u O F) p g H) e.bijective).mp
      (h.symm ▸ (targetSum H O F cover).bijective)

private abbrev ga := actualAffineSectionRing_grade q O (u O F)
private abbrev gb := actualAffineSectionRing_grade p (O' (g := g) O) (u' (g := g) O F)

private theorem flat_eq_on_power (cover : iSup O = ⊤) (d : ℕ) (b : K) (a : Grade (q := q) O F d) :
    actualRankOneSectionRingFlatBaseChangeEquiv H O F cover
        (b ⊗ₜ[R] actualAffineSectionRing_gradeInclusion q O (u O F) d a) =
      actualAffineSectionRing_gradeInclusion p (O' (g := g) O) (u' (g := g) O F) d
        (actualRankOnePowerFlatSectionEquiv H O F cover d (b ⊗ₜ[R] a)) := by
  change actualAffineSectionRing_tensorMap q O (u O F) p g H
    (b ⊗ₜ[R] (DirectSum.of (actualZariskiLinePowerSections O (u O F)) d a : A (q := q) O F)) = _
  rw [actualAffineSectionRing_tensorMap_tmul, actualRankOnePowerFlatSectionEquiv_tmul, map_smul]
  exact congrArg (fun z : B (p := p) (g := g) O F => b • z)
    (actualZariskiLineSectionRing_pullback_of O (u O F) g d a)

private theorem map_baseChange_grade (cover : iSup O = ⊤) (d : ℕ) :
    ((ga (q := q) O F d).baseChange K).map
        (actualRankOneSectionRingFlatBaseChangeEquiv H O F cover).toLinearEquiv.toLinearMap =
      gb (p := p) (g := g) O F d := by
  let e := actualRankOneSectionRingFlatBaseChangeEquiv H O F cover
  let L := actualAffineSectionRing_gradeInclusion q O (u O F) d
  let L' := actualAffineSectionRing_gradeInclusion p (O' (g := g) O) (u' (g := g) O F) d
  have hA : ga (q := q) O F d = LinearMap.range L :=
    actualAffineSectionRing_grade_eq_range q O (u O F) d
  have hB : gb (p := p) (g := g) O F d = LinearMap.range L' :=
    actualAffineSectionRing_grade_eq_range p (O' (g := g) O) (u' (g := g) O F) d
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    rw [Submodule.baseChange_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [hA] at ha
      obtain ⟨b,rfl⟩ := ha
      change e ((1 : K) ⊗ₜ[R] L b) ∈ _
      rw [flat_eq_on_power H O F cover d 1 b, hB]
      exact ⟨_,rfl⟩
    | zero => simpa only [map_zero] using (gb (p := p) (g := g) O F d).zero_mem
    | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
    | smul b x _ hx => simpa only [map_smul] using Submodule.smul_mem _ b hx
  · intro z hz
    rw [hB] at hz
    obtain ⟨a,rfl⟩ := hz
    let E := actualRankOnePowerFlatSectionEquiv H O F cover d
    let Q := TensorProduct.AlgebraTensorModule.lTensor K K L
    have hwQ (w : K ⊗[R] Grade (q := q) O F d) : Q w ∈ (ga (q := q) O F d).baseChange K := by
      induction w using TensorProduct.inductionOn with
      | tmul b v =>
        simp only [Q, TensorProduct.AlgebraTensorModule.lTensor_tmul]
        rw [Submodule.baseChange_eq_span]
        have h₁ : (1 : K) ⊗ₜ[R] L v ∈ Submodule.span K
            ((TensorProduct.mk R K _ 1) '' (ga (q := q) O F d : Set (A (q := q) O F))) :=
          Submodule.subset_span ⟨L v, hA.symm ▸ ⟨v,rfl⟩, rfl⟩
        have he : b ⊗ₜ[R] L v = b • ((1 : K) ⊗ₜ[R] L v) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [he]
        exact Submodule.smul_mem _ _ h₁
      | add x y hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    have eq (x) : e (Q x) = L' (E x) := by
      induction x using TensorProduct.inductionOn with
      | tmul b v =>
        simp only [Q, TensorProduct.AlgebraTensorModule.lTensor_tmul]
        exact flat_eq_on_power H O F cover d b v
      | add x y hx hy => simp only [map_add,hx,hy]
    obtain ⟨w,hw⟩ := E.surjective a
    exact ⟨Q w,hwQ w,(eq w).trans (congrArg L' hw)⟩

/-- The actual affine section-ring equivalence preserves the genuine
homogeneous components of the scalar-extended grading. -/
theorem actualRankOneSectionRingFlatBaseChangeEquiv_mem_grade
    (cover : iSup O = ⊤) (d : ℕ) (x : K ⊗[R] A (q := q) O F) :
    actualRankOneSectionRingFlatBaseChangeEquiv H O F cover x ∈ gb (p := p) (g := g) O F d ↔
      x ∈ (ga (q := q) O F d).baseChange K := by
  let e := actualRankOneSectionRingFlatBaseChangeEquiv H O F cover
  rw [← map_baseChange_grade H O F cover d]
  exact ⟨fun ⟨a,ha,h⟩ => e.injective h ▸ ha, fun h => ⟨x,h,rfl⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
