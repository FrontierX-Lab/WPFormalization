import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionAllFieldFiniteCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualFinitelyPresentedRelativeClosedFibreIso

/-! The original normalized affine morphism is an isomorphism on each
actual Cartesian fibre and hence on the original proper flat trinion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.ComponentStability WP.Geometry.RelativeP1 WP.Geometry.GroundSections
open WP.Geometry.SectionConormal WP.Geometry.NonzeroProjectiveLine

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
private abbrev ρ₀ (T : Type) [Field T] := Polynomial.evalRingHom (0 : T)
private abbrev L₀ (T : Type) [Field T] := Line T T (ρ₀ T)
private abbrev j₀ (T : Type) [Field T] := polynomialChart T T (ρ₀ T) false

private theorem pullbackInv_chartExt {S A B C D : Scheme.{0}} (g : A ⟶ S) (r : B ⟶ S)
    (u : pullback g r ≅ C) (w : C ⟶ B) (a b : D ⟶ C)
    (hu : u.inv ≫ pullback.snd g r = w)
    (h₁ : a ≫ u.inv ≫ pullback.fst g r = b ≫ u.inv ≫ pullback.fst g r)
    (h₂ : a ≫ w = b ≫ w) :
    a = b := by
  apply (cancel_mono u.inv).mp
  apply pullback.hom_ext
  · simpa only [Category.assoc] using h₁
  · simpa only [Category.assoc,hu] using h₂

set_option maxHeartbeats 180000 in
-- The exact polynomial coordinate compares the whole actual Cartesian field line.
private theorem isIso_actualTrinionFieldMap_of_finiteChart
    (K : Type) [Field K] (ρ : Polynomial K →+* R) (a : X F ⟶ Line K R ρ)
    (ha : a ≫ toBase K R ρ = q F)
    (T : Type) [Field T] [Algebra R T] (b : Y F T ≅ L₀ T)
    (hb : b.hom ≫ toBase T T (ρ₀ T) = p F T)
    (hChart : (j₀ T ≫ b.inv ≫ f F T) ≫ a =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap R T))) ≫
        polynomialChart K R ρ false) :
    IsIso (actualBaseChangedRelativeMap a (toBase K R ρ) (r T)) := by
  let g := toBase K R ρ
  let c := actualBaseChangedRelativeMap a g (r T)
  let d := pullback.congrHom (show q F = a ≫ g from ha.symm)
    (rfl : r T = r T)
  let ψ := (algebraMap R T).comp ρ
  let u := actualRelativeLine_affineBaseChangeIso ρ (algebraMap R T)
  let v := b.inv ≫ d.hom ≫ c ≫ u.hom
  have hU : u.hom ≫ toBase K T ψ = pullback.snd g (r T) := by
    have h := actualRelativeLine_affineBaseChangeIso_inv_over ρ (algebraMap R T)
    change u.inv ≫ pullback.snd g (r T) = toBase K T ψ at h
    rw [← h, u.hom_inv_id_assoc]
  have hDF : d.hom ≫ pullback.fst (a ≫ g) (r T) = f F T := by
    simp [d,pullback.congrHom,f]
  have hDS : d.hom ≫ pullback.snd (a ≫ g) (r T) = p F T := by
    change _ = pullback.snd (q F) (r T)
    simp [d,pullback.congrHom]
  have hb' : b.hom ≫ toBase T T (ρ₀ T) = p F T := hb
  have hVOver : v ≫ toBase K T ψ = toBase T T (ρ₀ T) := by
    simp only [v,c,Category.assoc,hU,actualBaseChangedRelativeMap_snd,hDS,
      ← hb',Iso.inv_hom_id_assoc]
  have hc : c ≫ pullback.fst g (r T) = pullback.fst (a ≫ g) (r T) ≫ a :=
    actualBaseChangedRelativeMap_fst a g (r T)
  have hdA : d.hom ≫ c ≫ pullback.fst g (r T) = f F T ≫ a := by
    rw [hc, ← Category.assoc, hDF]
  have hu' : u.inv ≫ pullback.snd g (r T) = toBase K T ψ :=
    actualRelativeLine_affineBaseChangeIso_inv_over ρ (algebraMap R T)
  have huChart : polynomialChart K T ψ false ≫ u.inv ≫ pullback.fst g (r T) =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap R T))) ≫
        polynomialChart K R ρ false := by
    simpa only [Category.assoc] using
      actualRelativeLine_affineBaseChangeIso_inv_chart ρ (algebraMap R T) false
  have hVChart : j₀ T ≫ v = polynomialChart K T ψ false := by
    apply pullbackInv_chartExt g (r T) u (toBase K T ψ) _ _ hu'
    · calc
        _ = (j₀ T ≫ b.inv) ≫ (d.hom ≫ c ≫ pullback.fst g (r T)) := by
          simp only [v, Category.assoc, u.hom_inv_id_assoc]
        _ = (j₀ T ≫ b.inv) ≫ (f F T ≫ a) :=
          congrArg (fun k => (j₀ T ≫ b.inv) ≫ k) hdA
        _ = _ := by
          rw [huChart]
          simpa only [Category.assoc] using hChart
    · calc
        _ = j₀ T ≫ toBase T T (ρ₀ T) :=
          (Category.assoc _ _ _).trans (congrArg (fun k => j₀ T ≫ k) hVOver)
        _ = _ := (WP.Geometry.RelativeP1.polynomialChart_ground T T (ρ₀ T) false).trans
          (WP.Geometry.RelativeP1.polynomialChart_ground K T ψ false).symm
  have hV : v = (actualRelativeLine_sameGroundIso (ρ₀ T) ψ).hom := by
    refine actualRelativeLine_fieldMorphism_eq_sameGroundIso T ψ v hVOver ?_
    rw [WP.Geometry.RelativeP1.polynomialChart_ground]
    change _ = sectionMorphism (Spec.map (CommRingCat.ofHom (C : T →+* Polynomial T))) _ ≫ _
    rw [actualPolynomialChart_sectionMorphism_X,Category.id_comp]
    exact hVChart
  let : IsIso v := hV.symm ▸ inferInstance
  let hComp : IsIso ((b.inv ≫ d.hom) ≫ c ≫ u.hom) := by
    simpa only [Category.assoc] using (inferInstanceAs (IsIso v))
  let hC : IsIso (c ≫ u.hom) := IsIso.of_isIso_comp_left (b.inv ≫ d.hom) _
  exact IsIso.of_isIso_comp_right c u.hom


set_option maxHeartbeats 180000 in
-- Identify the affine residue algebra field with the actual scheme residue at each original point.
/-- A whole original normalized Cartier section, generating at the third
mark, gives a marked isomorphism over the entire original affine base. -/
theorem exists_actualTrinion_markedRelativeLineIso_of_normalizedSection
    (K : Type) [Field K] (ρ : Polynomial K →+* R) (t : unit (X F) ⟶ M F)
    [IsIso (pull (σ F 0) (t₀ F))] [IsIso (pull (σ F 1) (t₀ F))]
    (h₀ : actualMarkedLineRatio (t₀ F) (σ F 0) t = 0)
    (h₁ : actualMarkedLineRatio (t₀ F) (σ F 1) t = 1)
    [IsIso (pull (σ F 2) t)] :
    Nonempty (MarkedFamilyIso (q F) (toBase K R ρ) (σ F)
      (originalRelativeMark K (basePoint K R ρ))) := by
  obtain ⟨a,ha,hMarks,hChart⟩ :=
    exists_actualTrinion_markedRelativeLineMorphism_with_all_fieldFiniteCharts F K ρ t h₀ h₁
  let g := toBase K R ρ
  have hFibres (z : Spec (CommRingCat.of R)) :
      IsIso (actualRelativeFibreMap a (rfl : a ≫ g = a ≫ g) z) := by
    let T := z.asIdeal.ResidueField
    obtain ⟨b,hb,hb'⟩ := hChart T
    have hF := isIso_actualTrinionFieldMap_of_finiteChart F K ρ a ha T b hb hb'
    let w := (Spec (CommRingCat.of R)).fromSpecResidueField z
    let d := asIso (Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of R) z).inv)
    let e := actualBaseChangedRelativeMap_arrowIso a g w a g (r T)
      (Iso.refl _) (Iso.refl _) d (by simp) (by simp)
      (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (CommRingCat.of R) z)
    have hW : IsIso (actualBaseChangedRelativeMap a g w) :=
      (MorphismProperty.arrow_mk_iso_iff (.isomorphisms Scheme) e).mpr hF
    exact hW
  let : IsProper (a ≫ g) := ha.symm ▸ (A F).prestable.proper
  let : Flat (a ≫ g) := ha.symm ▸ (A F).prestable.flat
  let : LocallyOfFinitePresentation (a ≫ g) := ha.symm ▸ (A F).prestable.lfp
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsProper g := by
    change IsProper (pullback.snd (lineStructureMorphism K) (basePoint K R ρ))
    infer_instance
  let : IsIso a := actualProperRelativeMap_isIso_of_fibreIsos a g hFibres
  exact ⟨⟨asIso a,ha,hMarks⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
