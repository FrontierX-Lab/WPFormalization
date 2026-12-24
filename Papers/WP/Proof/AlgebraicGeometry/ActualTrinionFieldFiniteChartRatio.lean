import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionFibreComplementarySection
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedLineIsoTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeInfinityFiniteChartCoordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualFunctionalUnitSectionSurjective

/-! Recover the full finite polynomial coordinate of the actual trinion
fibre section from its two actual normalized marks. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.RelativeP1 WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "pull" => actualMarkedLinePullSection

private theorem affineRatio_transport {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (f : Y ⟶ X) (τ : Spec (CommRingCat.of R) ⟶ Y) (σ : Spec (CommRingCat.of R) ⟶ X)
    (h : τ ≫ f = σ) {M : X.Modules} {N : Y.Modules}
    (e : (Scheme.Modules.pullback f).obj M ≅ N)
    (t₀ t₁ : unit X ⟶ M) (u₀ u₁ : unit Y ⟶ N)
    (h₀ : pull f t₀ ≫ e.hom = u₀) (h₁ : pull f t₁ ≫ e.hom = u₁)
    [IsIso (pull σ t₀)] :
    ∃ _ : IsIso (pull τ u₀), actualMarkedLineRatio u₀ τ u₁ = actualMarkedLineRatio t₀ σ t₁ := by
  subst σ
  let hIso := (actualMarkedLinePullSection_isIso_of_transport_iff f τ e t₀ u₀ h₀).mpr
    (inferInstanceAs (IsIso (pull (τ ≫ f) t₀)))
  let : IsIso (pull τ u₀) := hIso
  exact ⟨hIso,congrArg (fun r => (Scheme.ΓSpecIso (CommRingCat.of R)).hom r)
    (actualMarkedLinePullSection_ratio_eq_of_transport f τ e t₀ t₁ u₀ u₁ h₀ h₁)⟩

variable (K : Type) [Field K]
private abbrev ρ := Polynomial.evalRingHom (0 : K)
private abbrev L := Line K K (ρ K)
private abbrev p := toBase K K (ρ K)
private abbrev j := polynomialChart K K (ρ K) false
private abbrev marks : Fin 3 → (Spec (CommRingCat.of K) ⟶ L K) :=
  ![chartMark K K (ρ K) false 0, chartMark K K (ρ K) false 1, chartMark K K (ρ K) true 0]
variable (B : StableMarkedCurveFamily (Spec (CommRingCat.of K)) 0 3)
private abbrev d := actualSingleMarkDivisorSection B 2

set_option maxHeartbeats 2000000 in
-- The transported section is a whole original ideal functional on the exact affine model.
/-- For a three-marked field trinion, its actual normalized finite ratios
are the literal polynomial variable on the entire original finite chart. -/
theorem actualTrinionField_finiteChart_ratio_eq_X
    (a : B.prestable.curve ≅ L K) (hOver : a.hom ≫ p K = B.prestable.projection)
    (hMarks : ∀ i, B.prestable.marks i ≫ a.hom = marks K i)
    (t : unit B.prestable.curve ⟶ actualSingleMarkDivisorLine B 2)
    [i₀ : IsIso (pull (B.prestable.marks 0) (d K B))]
    [i₁ : IsIso (pull (B.prestable.marks 1) (d K B))]
    (h₀ : actualMarkedLineRatio (d K B) (B.prestable.marks 0) t = 0)
    (h₁ : actualMarkedLineRatio (d K B) (B.prestable.marks 1) t = 1) :
    ∃ _ : IsIso (pull (j K ≫ a.inv) (d K B)),
      actualMarkedLineRatio (d K B) (j K ≫ a.inv) t = X := by
  let C := stableMarkedCurveFamilyOfMarkedIso B (p K) (marks K) ⟨a,hOver,hMarks⟩
  have hGround : a.inv ≫ B.prestable.projection = C.prestable.projection := by
    change a.inv ≫ B.prestable.projection = p K
    rw [← hOver, Iso.inv_hom_id_assoc]
  have hMark (i : Fin 3) : C.prestable.marks i ≫ a.inv = B.prestable.marks i := by
    change marks K i ≫ a.inv = B.prestable.marks i
    rw [← hMarks, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let e := actualSingleMarkDivisorLine_pullbackIso_of_markedIso C B a.symm 2 (hMark 2)
  let s := pull a.inv t ≫ e.hom
  have hD : pull a.inv (d K B) ≫ e.hom = d K C :=
    actualSingleMarkDivisorSection_pullback_of_markedIso C B a.symm hGround 2 (hMark 2)
  have hC (i : Fin 3) [IsIso (pull (B.prestable.marks i) (d K B))] :
      ∃ _ : IsIso (pull (C.prestable.marks i) (d K C)),
        actualMarkedLineRatio (d K C) (C.prestable.marks i) s =
        actualMarkedLineRatio (d K B) (B.prestable.marks i) t :=
    affineRatio_transport a.inv (C.prestable.marks i) (B.prestable.marks i) (hMark i)
      e (d K B) t (d K C) s hD rfl
  obtain ⟨hIso₀,hr₀⟩ := hC 0
  obtain ⟨hIso₁,hr₁⟩ := hC 1
  let I := ideal (C.prestable.marks 2)
  obtain ⟨g,hg⟩ := actualFunctionalUnitSection_surjective I s
  have hComp : IsIso (comparison (j K) I (unit C.prestable.curve)) :=
    actualSingleMarkDivisorLine_homComparison_isIso_over_any_base C 2 (j K)
  have hC₀ : actualMarkedLineRatio (d K C) (C.prestable.marks 0)
      (actualFunctionalUnitSection g) = 0 := by
    rw [hg]
    exact hr₀.trans h₀
  have hC₁ : actualMarkedLineRatio (d K C) (C.prestable.marks 1)
      (actualFunctionalUnitSection g) = 1 := by
    rw [hg]
    exact hr₁.trans h₁
  obtain ⟨hGen,hX⟩ := @actualRelativeInfinity_finiteChart_ratio_eq_X K _ hComp
    g hIso₀ hIso₁ hC₀ hC₁
  let : IsIso (pull (j K) (d K C)) := hGen
  have hX' : actualMarkedLineRatio (d K C) (j K) s = X := by
    rw [← hg]
    exact hX
  let hOrig := (actualMarkedLinePullSection_isIso_of_transport_iff a.inv (j K) e
    (d K B) (d K C) hD).mp (inferInstanceAs (IsIso (pull (j K) (d K C))))
  let : IsIso (pull (j K ≫ a.inv) (d K B)) := hOrig
  have hRatio := actualMarkedLinePullSection_ratio_eq_of_transport a.inv (j K) e
    (d K B) t (d K C) s hD rfl
  exact ⟨hOrig, (congrArg (fun r => (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).hom r)
    hRatio).symm.trans hX'⟩

end WP.AlgebraicGeometry.MarkedCurves
