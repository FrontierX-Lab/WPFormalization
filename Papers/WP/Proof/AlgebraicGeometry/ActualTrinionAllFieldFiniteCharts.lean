import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionResidueFiniteChartMorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionFiniteMarkEvaluation

/-! The original normalized Cartier morphism has the actual coordinate
variable on every Cartesian field fibre of its original affine base. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.ComponentStability WP.Geometry.SectionConormal WP.Geometry.RelativeP1
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "pull" => actualMarkedLinePullSection

variable {R : Type} [CommRing R]
    (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)
private abbrev A := actualGenusZeroTrinionStableMarkedFamily F
private abbrev X := (A F).prestable.curve
private abbrev q := (A F).prestable.projection
private abbrev σ := (A F).prestable.marks
private abbrev M := actualSingleMarkDivisorLine (A F) 2
private abbrev t₀ := actualSingleMarkDivisorSection (A F) 2

private abbrev r (T : Type) [Field T] [Algebra R T] :=
  Spec.map (CommRingCat.ofHom (algebraMap R T))
private abbrev B (T : Type) [Field T] [Algebra R T] := cartesianStableFamily (A F) (r T)
private abbrev Y (T : Type) [Field T] [Algebra R T] := (B F T).prestable.curve
private abbrev p (T : Type) [Field T] [Algebra R T] := (B F T).prestable.projection
private abbrev f (T : Type) [Field T] [Algebra R T] := pullback.fst (q F) (r T)
private abbrev H (T : Type) [Field T] [Algebra R T] := IsPullback.of_hasPullback (q F) (r T)
private abbrev τ (T : Type) [Field T] [Algebra R T] := (B F T).prestable.marks
private abbrev u₀ (T : Type) [Field T] [Algebra R T] := actualSingleMarkDivisorSection (B F T) 2
private abbrev e (T : Type) [Field T] [Algebra R T] :=
  actualSingleMarkDivisorLine_baseChangeIso (A F) (r T) 2
private abbrev ρ₀ (T : Type) [Field T] := Polynomial.evalRingHom (0 : T)
private abbrev L₀ (T : Type) [Field T] := Line T T (ρ₀ T)
private abbrev j₀ (T : Type) [Field T] := polynomialChart T T (ρ₀ T) false

private theorem coefficient_congr_of_map_eq {X Z : Scheme.{0}} {g h : Z ⟶ X}
    (w : g = h) {M : X.Modules} (s t : unit X ⟶ M)
    [IsIso (pull g s)] [IsIso (pull h s)] :
    unitCoefficient (pull g t ≫ inv (pull g s)) = unitCoefficient (pull h t ≫ inv (pull h s)) := by
  subst h
  rfl

set_option maxHeartbeats 2650000 in
-- The finite chart coefficient is computed on the actual pulled-back Cartier line.
/-- The normalized original marked morphism has the literal polynomial
coordinate on the finite chart of every actual field fibre. -/
theorem exists_actualTrinion_markedRelativeLineMorphism_with_all_fieldFiniteCharts
    (K : Type) [Field K] (ρ : Polynomial K →+* R) (t : unit (X F) ⟶ M F)
    [IsIso (pull (σ F 0) (t₀ F))] [IsIso (pull (σ F 1) (t₀ F))]
    (ht₀ : actualMarkedLineRatio (t₀ F) (σ F 0) t = 0)
    (ht₁ : actualMarkedLineRatio (t₀ F) (σ F 1) t = 1)
    [IsIso (pull (σ F 2) t)] :
    ∃ a : X F ⟶ Line K R ρ, a ≫ toBase K R ρ = q F ∧
      (∀ i, σ F i ≫ a = originalRelativeMark K (basePoint K R ρ) i) ∧
      ∀ (T : Type) [Field T] [Algebra R T], ∃ b : Y F T ≅ L₀ T,
        b.hom ≫ toBase T T (ρ₀ T) = p F T ∧
        (j₀ T ≫ b.inv ≫ f F T) ≫ a =
          Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap R T))) ≫
            polynomialChart K R ρ false := by
  obtain ⟨a,ha,hMarks,hA,hChart⟩ :=
    exists_actualTrinion_markedRelativeLineMorphism_with_finiteChart (A F) K ρ t ht₀ ht₁
  refine ⟨a,ha,hMarks,?_⟩
  intro T _ _
  let u := pull (f F T) t ≫ (e F T).hom
  have hCanonical : pull (f F T) (t₀ F) ≫ (e F T).hom = u₀ F T := by
    change (unitPullbackIso (f F T)).inv ≫ (Scheme.Modules.pullback (f F T)).map (t₀ F) ≫
      (e F T).hom = u₀ F T
    rw [actualSingleMarkDivisorSection_baseChange]
    exact (unitPullbackIso (f F T)).inv_hom_id_assoc _
  have hm (i : Fin 3) : τ F T i ≫ f F T = r T ≫ σ F i :=
    cartesianMarks_fst (q F) (r T) (σ F) (A F).prestable.section_eq i
  let huG₀ : IsIso (pull (τ F T 0) (u₀ F T)) := actualTrinionFiniteMarkFrame (B F T) 0 (by decide)
  let huG₁ : IsIso (pull (τ F T 1) (u₀ F T)) := actualTrinionFiniteMarkFrame (B F T) 1 (by decide)
  have hu₀ : actualMarkedLineRatio (u₀ F T) (τ F T 0) u = 0 := by
    rw [actualMarkedLineRatio_affineBaseChange (σ F 0) (τ F T 0) (f F T) (hm 0)
      (e F T) (t₀ F) t (u₀ F T) u hCanonical rfl, ht₀, map_zero]
  have hu₁ : actualMarkedLineRatio (u₀ F T) (τ F T 1) u = 1 := by
    rw [actualMarkedLineRatio_affineBaseChange (σ F 1) (τ F T 1) (f F T) (hm 1)
      (e F T) (t₀ F) t (u₀ F T) u hCanonical rfl, ht₁, map_one]
  obtain ⟨b,hb,hbMark⟩ := exists_actualTrinionFibre_markedSelfFieldIso F T (r T)
  obtain ⟨hC,hX⟩ := @actualTrinionField_finiteChart_ratio_eq_X T _ (B F T) b hb hbMark
    u huG₀ huG₁ hu₀ hu₁
  let c := j₀ T ≫ b.inv
  let g := c ≫ f F T
  let : IsIso (pull c (u₀ F T)) := hC
  let hGen : IsIso (pull g (t₀ F)) :=
    (actualMarkedLinePullSection_isIso_of_transport_iff (f F T) c (e F T) (t₀ F) (u₀ F T)
      hCanonical).mp hC
  let : IsIso (pull g (t₀ F)) := hGen
  have hRaw := actualMarkedLinePullSection_ratio_eq_of_transport (f F T) c (e F T)
    (t₀ F) t (u₀ F T) u hCanonical rfl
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
    have hw : f F T (c z) = σ F 2 x := hx.symm
    obtain ⟨w,hw',_⟩ := Scheme.exists_preimage_of_isPullback
      (cartesianMarkedSection_isPullback (q F) (r T) (σ F) (A F).prestable.section_eq 2)
      (c z) x hw
    have he : c ≫ b.hom = j₀ T := by
      change (j₀ T ≫ b.inv) ≫ b.hom = _
      rw [Category.assoc, b.inv_hom_id, Category.comp_id]
    have hn : chartMark T T (ρ₀ T) true 0 w = j₀ T z := by
      have h := congrArg (fun v : Y F T => b.hom v) hw'
      change b.hom (τ F T 2 w) = b.hom (c z) at h
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hbMark 2, he] at h
      exact h
    have hz : j₀ T z ∈ Set.range (chartMark T T (ρ₀ T) true 0) := ⟨w,hn⟩
    rw [zero_chartMark_range] at hz
    exact hz ⟨z,rfl⟩
  let l := IsOpenImmersion.lift W.ι g hThrough
  have hl : l ≫ W.ι = g := IsOpenImmersion.lift_fac _ _ _
  let : IsIso (pull W.ι (t₀ F)) := hA
  let : IsIso (pull (l ≫ W.ι) (t₀ F)) := hl.symm ▸ hGen
  have hL := actualRelativeLineMorphism_comp_of_generatedChart ρ (q F) l (t₀ F) t a false hChart
  rw [(coefficient_congr_of_map_eq hl (t₀ F) t).trans hCoeff, hl] at hL
  have hGround : g ≫ q F =
      Spec.map (CommRingCat.ofHom (Polynomial.C : T →+* Polynomial T)) ≫ r T := by
    change (c ≫ f F T) ≫ q F = _
    rw [Category.assoc, (H F T).w, ← Category.assoc]
    have hb' : b.hom ≫ toBase T T (ρ₀ T) = p F T := hb
    have hP : b.inv ≫ p F T = toBase T T (ρ₀ T) := by
      rw [← hb', Iso.inv_hom_id_assoc]
    change ((j₀ T ≫ b.inv) ≫ p F T) ≫ _ = _
    rw [Category.assoc (j₀ T), hP]
    exact congrArg (· ≫ r T) (polynomialChart_ground T T (ρ₀ T) false)
  rw [hGround, actualPolynomialChart_sectionMorphism_X_scalarChange] at hL
  exact ⟨b,hb,hL⟩

end WP.AlgebraicGeometry.MarkedCurves
