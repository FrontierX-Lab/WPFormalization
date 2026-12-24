import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjPreimage
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjInheritedNaturality

/-! Testing a morphism on one homogeneous localization using the
original frame charts of the reconstructed scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization TopologicalSpace Opposite
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem chart_ext {T Y Z W : Scheme.{0}} (j : T ⟶ Z) [IsOpenImmersion j]
    (e : Y ⟶ Z) [IsIso e] {ι : Type} (U : ι → Y.Opens)
    (q : ∀ i, (U i).toScheme ⟶ T)
    (h : ∀ i, q i ≫ j = (U i).ι ≫ e) (hU : e ⁻¹ᵁ j.opensRange = iSup U)
    (a b : T ⟶ W) (hab : ∀ i, q i ≫ a = q i ≫ b) : a = b := by
  have hc (t : T) : ∃ i, t ∈ Set.range (q i) := by
    let y := inv e (j t)
    have he : e y = j t :=
      congrArg (fun f : Z ⟶ Z => f (j t)) (IsIso.inv_hom_id e)
    have hy : y ∈ e ⁻¹ᵁ j.opensRange := ⟨t, he.symm⟩
    rw [hU] at hy
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
    let z : (U i).toScheme := ⟨y, hi⟩
    refine ⟨i, z, j.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun f : (U i).toScheme ⟶ Z => f z) (h i)).trans he
  have ho (i : ι) : IsOpenImmersion (q i) := by
    let : IsOpenImmersion (q i ≫ j) := by rw [h]; infer_instance
    exact IsOpenImmersion.of_comp (q i) j
  let V : T.OpenCover := Scheme.Cover.mkOfCovers ι (fun i => (U i).toScheme) q hc ho
  apply V.hom_ext
  exact hab

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens)
    (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "A" => actualZariskiLineSectionRing O u
local notation "𝒢" => actualZariskiLineSectionRing_grade O u
local notation "Grade" => actualZariskiLinePowerSections O u

private abbrev x {d : ℕ} (s : Grade d) : A :=
  actualZariskiLineSectionRing_gradeInclusion O u d s
private abbrev W {d : ℕ} (s : Grade d) (i : ι) :=
  actualZariskiLinePowerSections_chartOpen O u s i
private abbrev evalOn {d : ℕ} (s : Grade d) (i : ι) :=
  actualZariskiLineSectionRing_chartOpenEval O u s i

private theorem unit_on {d : ℕ} (s : Grade d) (i : ι) :
    IsUnit (evalOn O u s i (x O u s)) := by
  unfold evalOn actualZariskiLineSectionRing_chartOpenEval
  rw [RingHom.comp_apply]
  change IsUnit ((X.presheaf.map (homOfLE (X.basicOpen_le (f := s.val i))).op).hom
    (actualZariskiLineSectionRing_chart O u i (DirectSum.of Grade d s)))
  rw [actualZariskiLineSectionRing_chart_of]
  exact X.toRingedSpace.isUnit_res_basicOpen (s.val i)

/-- The map on a single homogeneous localization is determined on
the original nonvanishing charts, including after a change of ground. -/
theorem actualPowerChartMap_ext (hu : ∀ i j, IsUnit (u i j))
    (hc : actualZariskiLineSectionProj_hasPositiveCover O u)
    [IsIso (actualZariskiLineSectionProj_comparison O u hu hc)]
    {d : ℕ} (hd : 0 < d) (s : Grade d) (z : A) (hz : z = x O u s)
    {Z : Scheme.{0}} (a b : Spec (CommRingCat.of (Away 𝒢 z)) ⟶ Z)
    (h : ∀ i, let v := (W O u s i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (actualHomogeneousAwayEvaluation (G := 𝒢) (evalOn O u s i) z
          (hz.symm ▸ unit_on O u s i)))
      v ≫ a = v ≫ b) : a = b := by
  subst z
  have hx : x O u s ∈ 𝒢 d := ⟨s, rfl⟩
  let q (i : ι) := (W O u s i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (actualHomogeneousAwayEvaluation (G := 𝒢) (evalOn O u s i) (x O u s) (unit_on O u s i)))
  refine chart_ext (Proj.awayι 𝒢 (x O u s) hx hd)
    (actualZariskiLineSectionProj_comparison O u hu hc) (W O u s) q ?_ ?_ a b h
  · intro i
    unfold q
    rw [Category.assoc, actualZariskiLineSectionProj_comparison_chart O u hu hc s i hd]
    rfl
  · rw [Proj.opensRange_awayι]
    exact actualZariskiLineSectionProj_comparison_preimage O u s hd hu hc

end WP.AlgebraicGeometry.MarkedCurves
