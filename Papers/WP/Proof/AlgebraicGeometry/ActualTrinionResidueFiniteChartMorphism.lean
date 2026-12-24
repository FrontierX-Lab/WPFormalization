import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionProjectiveMorphismFromResidue
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionSelfFieldIso
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionFieldFiniteChartRatio
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeLineGeneratedChart
import Papers.WP.Proof.AlgebraicGeometry.ActualPolynomialChartScalarMorphism

/-! The genuine marked trinion morphism retains the whole normalized
finite polynomial chart of its literal residue fibre. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.UnitPullback
open WP.Geometry.ComponentStability WP.Geometry.RelativeP1 WP.Geometry.GroundSections
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "pull" => actualMarkedLinePullSection

variable {R : Type} [CommRing R] [IsLocalRing R]
private abbrev k := IsLocalRing.ResidueField R
private abbrev r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
private abbrev ρ₀ := Polynomial.evalRingHom (0 : k (R := R))
private abbrev L₀ := Line (k (R := R)) (k (R := R)) (ρ₀ (R := R))
private abbrev j₀ := polynomialChart (k (R := R)) (k (R := R)) (ρ₀ (R := R)) false

variable (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)
private abbrev A := actualGenusZeroTrinionStableMarkedFamily F
private abbrev B := cartesianStableFamily (A F) (r (R := R))
private abbrev X := (A F).prestable.curve
private abbrev Y := (B F).prestable.curve
private abbrev q := (A F).prestable.projection
private abbrev p := (B F).prestable.projection
private abbrev f := pullback.fst (q F) (r (R := R))
private abbrev H := IsPullback.of_hasPullback (q F) (r (R := R))
private abbrev σ := (A F).prestable.marks
private abbrev τ := (B F).prestable.marks
private abbrev M := actualSingleMarkDivisorLine (A F) 2
private abbrev N := actualSingleMarkDivisorLine (B F) 2
private abbrev t₀ := actualSingleMarkDivisorSection (A F) 2
private abbrev u₀ := actualSingleMarkDivisorSection (B F) 2
private abbrev e := actualSingleMarkDivisorLine_baseChangeIso (A F) (r (R := R)) 2
private abbrev topPull := actualGroundPullbackSection (q F) (p F) (f F) (H F).w
  (M F) (N F) (e F).hom ⊤

omit [IsLocalRing R] in
private theorem fieldMarkFrame (i : Fin 3) (hi : i ≠ 2) :
    IsIso (pull (σ F i) (t₀ F)) := by
  let : IsIso ((Scheme.Modules.pullback (σ F i)).map (t₀ F)) :=
    actualSingleMarkDivisorSection_pullback_isIso_off_range (A F) 2 (σ F i)
      ((A F).prestable.disjoint hi)
  unfold actualMarkedLinePullSection
  infer_instance

private theorem closedCanonicalSection :
    pull (f F) (t₀ F) ≫ (e F).hom = u₀ F := by
  change (unitPullbackIso (f F)).inv ≫
    (Scheme.Modules.pullback (f F)).map (t₀ F) ≫ (e F).hom = u₀ F
  rw [actualSingleMarkDivisorSection_baseChange]
  exact (unitPullbackIso (f F)).inv_hom_id_assoc _

set_option maxHeartbeats 1650000 in
-- The lift is normalized on the original marks and retains its exact original fibre section.
private theorem exists_normalizedLift (u : unit (Y F) ⟶ N F)
    [IsIso (pull (τ F 0) (u₀ F))] [IsIso (pull (τ F 1) (u₀ F))]
    [IsIso (pull (τ F 2) u)]
    (hu₀ : actualMarkedLineRatio (u₀ F) (τ F 0) u = 0)
    (hu₁ : actualMarkedLineRatio (u₀ F) (τ F 1) u = 1)
    (hSurj : Function.Surjective (topPull F)) :
    ∃ (t : unit (X F) ⟶ M F) (_ : IsIso (pull (σ F 0) (t₀ F)))
      (_ : IsIso (pull (σ F 1) (t₀ F))),
      actualMarkedLineRatio (t₀ F) (σ F 0) t = 0 ∧
      actualMarkedLineRatio (t₀ F) (σ F 1) t = 1 ∧
      IsIso (pull (σ F 2) t) ∧ pull (f F) t ≫ (e F).hom = u := by
  obtain ⟨t,ht⟩ := exists_actualGlobalUnitSectionLift (q F) (p F) (f F) (H F).w
    (M F) (N F) (e F).hom hSurj u
  have hw (i : Fin 3) : τ F i ≫ f F = r (R := R) ≫ σ F i :=
    cartesianMarks_fst (q F) (r (R := R)) (σ F) (A F).prestable.section_eq i
  let : IsIso (pull (σ F 2) t) :=
    actualClosedMarkDivisorSection_isIso_of_residueGenerator (A F) 2
      (σ F 2) (τ F 2) (f F) (hw 2) (e F) t u ht
  let : IsIso (pull (σ F 0) (t₀ F)) := fieldMarkFrame F 0 (by decide)
  let : IsIso (pull (σ F 1) (t₀ F)) := fieldMarkFrame F 1 (by decide)
  have hR₀ := actualClosedMarkSectionRatio_eq_residue (σ F 0) (τ F 0) (f F) (hw 0)
    (e F) (t₀ F) t (u₀ F) u (closedCanonicalSection F) ht
  have hR₁ := actualClosedMarkSectionRatio_eq_residue (σ F 1) (τ F 1) (f F) (hw 1)
    (e F) (t₀ F) t (u₀ F) u (closedCanonicalSection F) ht
  have hU : IsUnit (actualMarkedLineRatio (t₀ F) (σ F 1) t -
      actualMarkedLineRatio (t₀ F) (σ F 0) t) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_sub, ← hR₀, ← hR₁, hu₀, hu₁, sub_zero]
    exact one_ne_zero
  have hZero : pull (σ F 2) (t₀ F) = 0 := by
    unfold actualMarkedLinePullSection
    rw [actualSingleMarkDivisorSection_pullback_along_mark_zero, CategoryTheory.Limits.comp_zero]
  obtain ⟨t',h₀,h₁,hG,hEq⟩ := exists_actualMarkedLineSection_normalized_preserving_baseChange
    (q F) (t₀ F) (p F) (f F) (H F).w (σ F 0) (σ F 1) (σ F 2)
    ((A F).prestable.section_eq 0) ((A F).prestable.section_eq 1) ((A F).prestable.section_eq 2)
    t hZero hU (hR₀.symm.trans hu₀) (hR₁.symm.trans hu₁)
  exact ⟨t',inferInstance,inferInstance,h₀,h₁,hG,(congrArg (· ≫ (e F).hom) hEq).trans ht⟩

private theorem coefficient_congr_of_map_eq {X Z : Scheme.{0}} {g h : Z ⟶ X}
    (w : g = h) {M : X.Modules} (s t : unit X ⟶ M)
    [IsIso (pull g s)] [IsIso (pull h s)] :
    unitCoefficient (pull g t ≫ inv (pull g s)) = unitCoefficient (pull h t ≫ inv (pull h s)) := by
  subst h
  rfl

set_option maxHeartbeats 2300000 in
-- All finite-chart numerator and denominator computations use the original lifted sections.
/-- The genuine marked relative morphism can be chosen with the
literal normalized affine coordinate on the whole closed finite chart. -/
theorem exists_actualTrinion_markedRelativeLineMorphism_with_residueFiniteChart
    (K : Type) [Field K] (ρ : Polynomial K →+* R) (hSurj : Function.Surjective (topPull F)) :
    ∃ a : X F ⟶ Line K R ρ, a ≫ toBase K R ρ = q F ∧
      (∀ i, σ F i ≫ a = originalRelativeMark K (basePoint K R ρ) i) ∧
      ∃ b : Y F ≅ L₀ (R := R),
        b.hom ≫ toBase (k (R := R)) (k (R := R)) (ρ₀ (R := R)) = p F ∧
        (j₀ (R := R) ≫ b.inv ≫ f F) ≫ a =
          Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (IsLocalRing.residue R))) ≫
            polynomialChart K R ρ false := by
  let T := k (R := R)
  obtain ⟨u,huG₀,huG₁,huG,hu₀,hu₁⟩ :=
    exists_actualTrinionFibre_normalizedComplementarySection F T (r (R := R))
  let : IsIso (pull (τ F 0) (u₀ F)) := huG₀
  let : IsIso (pull (τ F 1) (u₀ F)) := huG₁
  let : IsIso (pull (τ F 2) u) := huG
  obtain ⟨t,htG₀,htG₁,ht₀,ht₁,htG,ht⟩ := exists_normalizedLift F u hu₀ hu₁ hSurj
  let : IsIso (pull (σ F 2) t) := htG
  obtain ⟨a,ha,hMarks,hA,hChart⟩ :=
    exists_actualTrinion_markedRelativeLineMorphism_with_finiteChart (A F) K ρ t ht₀ ht₁
  obtain ⟨b,hb,hbMark⟩ := exists_actualTrinionFibre_markedSelfFieldIso F T (r (R := R))
  obtain ⟨hC,hX⟩ := @actualTrinionField_finiteChart_ratio_eq_X T _ (B F) b hb hbMark
    u huG₀ huG₁ hu₀ hu₁
  let c := j₀ (R := R) ≫ b.inv
  let g := c ≫ f F
  let : IsIso (pull c (u₀ F)) := hC
  let hGen : IsIso (pull g (t₀ F)) :=
    (actualMarkedLinePullSection_isIso_of_transport_iff (f F) c (e F) (t₀ F) (u₀ F)
      (closedCanonicalSection F)).mp hC
  let : IsIso (pull g (t₀ F)) := hGen
  have hRaw := actualMarkedLinePullSection_ratio_eq_of_transport (f F) c (e F)
    (t₀ F) t (u₀ F) u (closedCanonicalSection F) ht
  have hCoeff : unitCoefficient (pull g t ≫ inv (pull g (t₀ F))) =
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial T))).inv Polynomial.X := by
    let I := Scheme.ΓSpecIso (CommRingCat.of (Polynomial T))
    apply I.commRingCatIsoToRingEquiv.injective
    change I.hom (unitCoefficient (pull g t ≫ inv (pull g (t₀ F)))) = I.hom (I.inv Polynomial.X)
    rw [← hRaw]
    exact hX.trans (ConcreteCategory.congr_hom I.inv_hom_id Polynomial.X).symm
  let : IsClosedImmersion (σ F 2) := stableMarked_section_isClosedImmersion (A F) 2
  let W := actualSectionComplement (σ F 2)
  have hThrough : Set.range g ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩ ⟨x,hx⟩
    have hw : f F (c z) = σ F 2 x := hx.symm
    obtain ⟨w,hw',_⟩ := Scheme.exists_preimage_of_isPullback
      (cartesianMarkedSection_isPullback (q F) (r (R := R)) (σ F) (A F).prestable.section_eq 2)
      (c z) x hw
    have he : c ≫ b.hom = j₀ (R := R) := by
      change (j₀ (R := R) ≫ b.inv) ≫ b.hom = _
      rw [Category.assoc, b.inv_hom_id, Category.comp_id]
    have hn : chartMark T T (ρ₀ (R := R)) true 0 w = j₀ (R := R) z := by
      have h := congrArg (fun v : Y F => b.hom v) hw'
      change b.hom (τ F 2 w) = b.hom (c z) at h
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hbMark 2, he] at h
      exact h
    have hz : j₀ (R := R) z ∈ Set.range (chartMark T T (ρ₀ (R := R)) true 0) := ⟨w,hn⟩
    rw [zero_chartMark_range] at hz
    exact hz ⟨z,rfl⟩
  let l := IsOpenImmersion.lift W.ι g hThrough
  have hl : l ≫ W.ι = g := IsOpenImmersion.lift_fac _ _ _
  let : IsIso (pull W.ι (t₀ F)) := hA
  let : IsIso (pull (l ≫ W.ι) (t₀ F)) := hl.symm ▸ hGen
  have hL := actualRelativeLineMorphism_comp_of_generatedChart ρ (q F) l (t₀ F) t a false hChart
  rw [(coefficient_congr_of_map_eq hl (t₀ F) t).trans hCoeff, hl] at hL
  have hGround : g ≫ q F =
      Spec.map (CommRingCat.ofHom (Polynomial.C : T →+* Polynomial T)) ≫ r (R := R) := by
    change (c ≫ f F) ≫ q F = _
    rw [Category.assoc, (H F).w, ← Category.assoc]
    have hb' : b.hom ≫ toBase T T (ρ₀ (R := R)) = p F := hb
    have hP : b.inv ≫ p F = toBase T T (ρ₀ (R := R)) := by
      rw [← hb', Iso.inv_hom_id_assoc]
    change ((j₀ (R := R) ≫ b.inv) ≫ p F) ≫ _ = _
    rw [Category.assoc (j₀ (R := R)), hP]
    exact congrArg (· ≫ r (R := R)) (polynomialChart_ground T T (ρ₀ (R := R)) false)
  rw [hGround, actualPolynomialChart_sectionMorphism_X_scalarChange] at hL
  exact ⟨a,ha,hMarks,b,hb,hL⟩

/-- A genuine lifting of closed-fibre sections supplies a whole original
Cartier section with normalized finite ratios and a generator at the third mark. -/
theorem exists_actualTrinion_normalizedSection_of_residueSections
    (hSurj : Function.Surjective (topPull F)) :
    ∃ (t : unit (X F) ⟶ M F) (_ : IsIso (pull (σ F 0) (t₀ F)))
      (_ : IsIso (pull (σ F 1) (t₀ F))),
      actualMarkedLineRatio (t₀ F) (σ F 0) t = 0 ∧
      actualMarkedLineRatio (t₀ F) (σ F 1) t = 1 ∧ IsIso (pull (σ F 2) t) := by
  obtain ⟨u,huG₀,huG₁,huG,hu₀,hu₁⟩ :=
    exists_actualTrinionFibre_normalizedComplementarySection F (k (R := R)) (r (R := R))
  let : IsIso (pull (τ F 0) (u₀ F)) := huG₀
  let : IsIso (pull (τ F 1) (u₀ F)) := huG₁
  let : IsIso (pull (τ F 2) u) := huG
  obtain ⟨t,hg₀,hg₁,h₀,h₁,hg,_⟩ := exists_normalizedLift F u hu₀ hu₁ hSurj
  exact ⟨t,hg₀,hg₁,h₀,h₁,hg⟩

end WP.AlgebraicGeometry.MarkedCurves
