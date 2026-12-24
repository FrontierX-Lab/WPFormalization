import Papers.WP.Proof.AlgebraicGeometry.ActualHomogeneousAwayChartEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjComparison

/-! The original section Proj comparison is natural on an aligned
chart whenever the literal homogeneous coefficients agree there. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization
open scoped DirectSum

namespace WP.AlgebraicGeometry

variable {X Y : Scheme.{0}} {ι κ : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
  (P : κ → Y.Opens) (v : ∀ i j, Γ(Y, P i ⊓ P j))

private abbrev coeff {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d) :=
  actualZariskiLineSectionRing_gradeInclusion W w d s

private theorem coeff_mem {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d) :
    coeff W w s ∈ actualZariskiLineSectionRing_grade W w d :=
  ⟨s, rfl⟩

private abbrev chart {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d) (i : I) :=
  actualZariskiLinePowerSections_chartOpen W w s i

private abbrev chartEval {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d) (i : I) :=
  actualZariskiLineSectionRing_chartOpenEval W w s i

private theorem evalUnit {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d) (i : I) :
    IsUnit (chartEval W w s i (coeff W w s)) := by
  unfold chartEval actualZariskiLineSectionRing_chartOpenEval
  rw [RingHom.comp_apply]
  change IsUnit ((Z.presheaf.map (homOfLE (Z.basicOpen_le (f := s.val i))).op).hom
    (actualZariskiLineSectionRing_chart W w i
      (DirectSum.of (actualZariskiLinePowerSections W w) d s)))
  rw [actualZariskiLineSectionRing_chart_of]
  exact Z.toRingedSpace.isUnit_res_basicOpen (s.val i)

private theorem chartMap_denominator {Z : Scheme.{0}} {I : Type} (W : I → Z.Opens)
    (w : ∀ i j, Γ(Z, W i ⊓ W j)) {d : ℕ} (s : actualZariskiLinePowerSections W w d)
    (i : I) (hd : 0 < d) (x : actualZariskiLineSectionRing W w)
    (hx : x = coeff W w s) (hxdeg : x ∈ actualZariskiLineSectionRing_grade W w d) :
    actualZariskiLineSectionProj_chartMap W w s i hd =
      (chart W w s i).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (actualHomogeneousAwayEvaluation
          (G := actualZariskiLineSectionRing_grade W w)
          (chartEval W w s i) x (hx.symm ▸ evalUnit W w s i))) ≫
        Proj.awayι (actualZariskiLineSectionRing_grade W w) x hxdeg hd := by
  subst x
  rfl

local notation "A" => actualZariskiLineSectionRing O u
local notation "B" => actualZariskiLineSectionRing P v
local notation "𝒢" => actualZariskiLineSectionRing_grade O u
local notation "𝒣" => actualZariskiLineSectionRing_grade P v

set_option maxHeartbeats 700000 in
-- Both chart maps use the same actual homogeneous denominator after transport.
/-- An aligned original chart computes the naturality of the actual
section Proj morphism by true homogeneous fraction evaluation. -/
theorem actualZariskiLineSectionProj_chartMap_natural
    (f : Y ⟶ X) (φ : 𝒢 →+*ᵍ 𝒣)
    (hirr : HomogeneousIdeal.irrelevant 𝒣 ≤ (HomogeneousIdeal.irrelevant 𝒢).map φ)
    {d : ℕ} (hd : 0 < d) (s : actualZariskiLinePowerSections O u d)
    (t : actualZariskiLinePowerSections P v d) (ht : φ (coeff O u s) = coeff P v t)
    (i : ι) (j : κ) (hD : chart P v t j ≤ f ⁻¹ᵁ chart O u s i)
    (hEval : ∀ (n : ℕ) (x : A), x ∈ 𝒢 n →
      chartEval P v t j (φ x) = f.appLE _ _ hD (chartEval O u s i x)) :
    actualZariskiLineSectionProj_chartMap P v t j hd ≫ Proj.map φ hirr =
      f.resLE _ _ hD ≫ actualZariskiLineSectionProj_chartMap O u s i hd := by
  let z := coeff O u s
  let D₀ := chart O u s i
  let D₁ := chart P v t j
  let a := f.appLE D₀ D₁ hD
  let r := chartEval O u s i
  let r' := chartEval P v t j
  let ha : z ∈ 𝒢 d := coeff_mem O u s
  let hz : IsUnit (r z) := evalUnit O u s i
  let hz' : IsUnit (r' (φ z)) := ht.symm ▸ evalUnit P v t j
  let E := actualHomogeneousAwayEvaluation (G := 𝒢) r z hz
  let E' := actualHomogeneousAwayEvaluation (G := 𝒣) r' (φ z) hz'
  have hEq : E'.comp (Away.map φ z) = a.hom.comp E :=
    actualHomogeneousAwayEvaluation_natural φ r r' a.hom z ha hz hEval
  rw [chartMap_denominator P v t j hd (φ z) ht (φ.map_mem ha),
    chartMap_denominator O u s i hd z rfl ha]
  change (D₁.toSpecΓ ≫ Spec.map (CommRingCat.ofHom E') ≫
      Proj.awayι _ (φ z) (φ.map_mem ha) hd) ≫ Proj.map φ hirr =
    f.resLE D₀ D₁ hD ≫ D₀.toSpecΓ ≫ Spec.map (CommRingCat.ofHom E) ≫ Proj.awayι _ z ha hd
  simp only [Category.assoc]
  rw [Proj.awayι_comp_map φ hirr hd z ha, ← Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc f D₀ D₁ hD,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  apply congrArg (fun g => D₁.toSpecΓ ≫ Spec.map g ≫ Proj.awayι _ z ha hd)
  exact CommRingCat.hom_ext hEq

end WP.AlgebraicGeometry
