import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionFiniteMarkEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualFunctionalUnitSectionSurjective
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorMarkedIso
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeInfinityNormalizedGenerator
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedClosedCoverDescent
import Papers.WP.Proof.Geometry.RelativeProjectiveLineStandardMark

/-! A normalized actual section generates at the remaining mark on the
original trinion once its marked identification with the relative line is known. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.RelativeP1
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "pull" => actualMarkedLinePullSection

variable {R : Type} [CommRing R] (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3)
private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev σ := F.prestable.marks
private abbrev M := actualSingleMarkDivisorLine F 2
private abbrev t₀ := actualSingleMarkDivisorSection F 2

set_option maxHeartbeats 1950000 in
-- All three section evaluations use the original Cartesian marked ideal comparison.
/-- Any section with finite evaluations zero and one is a genuine
generator at the third mark of the original isomorphic relative line. -/
theorem actualTrinionNormalizedSection_generates_of_markedIso
    (K : Type) [Field K] (ρ : Polynomial K →+* R)
    (a : MarkedFamilyIso (q F) (toBase K R ρ) (σ F)
      (originalRelativeMark K (basePoint K R ρ)))
    (t : unit (X F) ⟶ M F)
    [IsIso (pull (σ F 0) (t₀ F))] [IsIso (pull (σ F 1) (t₀ F))]
    (h₀ : actualMarkedLineRatio (t₀ F) (σ F 0) t = 0)
    (h₁ : actualMarkedLineRatio (t₀ F) (σ F 1) t = 1) :
    IsIso (pull (σ F 2) t) := by
  let marks : Fin 3 → (Spec (CommRingCat.of R) ⟶ Line K R ρ) :=
    ![chartMark K R ρ false 0, chartMark K R ρ false 1, chartMark K R ρ true 0]
  let b : MarkedFamilyIso (q F) (toBase K R ρ) (σ F) marks :=
    ⟨a.iso,a.hom_over,fun i => (a.marks i).trans (originalRelativeMark_charts K R ρ i)⟩
  let B := stableMarkedCurveFamilyOfMarkedIso F _ marks b
  have hb (i : Fin 3) : σ B i ≫ b.iso.inv = σ F i := b.symm.marks i
  let e := actualSingleMarkDivisorLine_pullbackIso_of_markedIso B F b.iso.symm 2 (hb 2)
  let u := pull b.iso.inv t ≫ e.hom
  have he : pull b.iso.inv (t₀ F) ≫ e.hom = t₀ B :=
    actualSingleMarkDivisorSection_pullback_of_markedIso B F b.iso.symm b.symm.hom_over 2 (hb 2)
  let hB₀ : IsIso (pull (σ B 0) (t₀ B)) := actualTrinionFiniteMarkFrame B 0 (by decide)
  let hB₁ : IsIso (pull (σ B 1) (t₀ B)) := actualTrinionFiniteMarkFrame B 1 (by decide)
  have hRatio (i : Fin 3) (hi : i ≠ 2) :
      letI := actualTrinionFiniteMarkFrame F i hi
      letI := actualTrinionFiniteMarkFrame B i hi
      actualMarkedLineRatio (t₀ B) (σ B i) u = actualMarkedLineRatio (t₀ F) (σ F i) t := by
    let : IsIso (pull (σ F i) (t₀ F)) := actualTrinionFiniteMarkFrame F i hi
    let : IsIso (pull (σ B i) (t₀ B)) := actualTrinionFiniteMarkFrame B i hi
    have hw : σ B i ≫ b.iso.inv = Spec.map (CommRingCat.ofHom (algebraMap R R)) ≫ σ F i := by
      change _ = Spec.map (𝟙 (CommRingCat.of R)) ≫ _
      rw [Spec.map_id, Category.id_comp]
      exact hb i
    exact actualMarkedLineRatio_affineBaseChange (σ F i) (σ B i) b.iso.inv hw e
      (t₀ F) t (t₀ B) u he rfl
  obtain ⟨g,hg⟩ := actualFunctionalUnitSection_surjective (ideal (σ B 2)) u
  have hComp (j : Bool) := actualSingleMarkDivisorLine_homComparison_isIso_over_any_base B 2
    (polynomialChart K R ρ j)
  have hC₀ : actualMarkedLineRatio (t₀ B) (σ B 0) (actualFunctionalUnitSection g) = 0 :=
    (congrArg (actualMarkedLineRatio (t₀ B) (σ B 0)) hg).trans ((hRatio 0 (by decide)).trans h₀)
  have hC₁ : actualMarkedLineRatio (t₀ B) (σ B 1) (actualFunctionalUnitSection g) = 1 :=
    (congrArg (actualMarkedLineRatio (t₀ B) (σ B 1)) hg).trans ((hRatio 1 (by decide)).trans h₁)
  let hGen := @actualRelativeInfinity_normalizedSection_generator
    K R _ _ ρ hComp g hB₀ hB₁ hC₀ hC₁
  have hu : IsIso (pull (polynomialChart K R ρ true) u) :=
    congrArg (pull (polynomialChart K R ρ true)) hg ▸ hGen
  let j := polynomialChart K R ρ true
  let i := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : R)))
  let : IsIso (pull j u) := hu
  have hi : IsIso (pull i (pull j u)) := by
    change IsIso ((unitPullbackIso i).inv ≫ (Scheme.Modules.pullback i).map (pull j u))
    infer_instance
  have hB : IsIso (pull (σ B 2) u) := (actualMarkedLinePullSection_isIso_comp_iff j i u).mp hi
  have hf := (actualMarkedLinePullSection_isIso_of_transport_iff b.iso.inv (σ B 2) e t u rfl).mp hB
  rwa [hb 2] at hf

end WP.AlgebraicGeometry.MarkedCurves
