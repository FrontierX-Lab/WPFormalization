import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionResidueFiniteChartMorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreRestrictIso

/-! The actual marked relative morphism induced by the normalized lifted
line sections is an isomorphism on the whole original Cartesian closed fibre. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.ComponentStability WP.Geometry.RelativeP1 WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R]
private abbrev k := IsLocalRing.ResidueField R
private abbrev φ := IsLocalRing.residue R
private abbrev r := Spec.map (CommRingCat.ofHom (φ (R := R)))
private abbrev ρ₀ := Polynomial.evalRingHom (0 : k (R := R))
private abbrev j₀ := polynomialChart (k (R := R)) (k (R := R)) (ρ₀ (R := R)) false

variable (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)
private abbrev A := actualGenusZeroTrinionStableMarkedFamily F
private abbrev B := cartesianStableFamily (A F) (r (R := R))
private abbrev X := (A F).prestable.curve
private abbrev q := (A F).prestable.projection
private abbrev p := (B F).prestable.projection
private abbrev f := pullback.fst (q F) (r (R := R))
private abbrev H := IsPullback.of_hasPullback (q F) (r (R := R))
private abbrev σ := (A F).prestable.marks
private abbrev M := actualSingleMarkDivisorLine (A F) 2
private abbrev N := actualSingleMarkDivisorLine (B F) 2
private abbrev e := actualSingleMarkDivisorLine_baseChangeIso (A F) (r (R := R)) 2
private abbrev topPull := actualGroundPullbackSection (q F) (p F) (f F) (H F).w
  (M F) (N F) (e F).hom ⊤

set_option maxHeartbeats 1900000 in
-- The dense chart computation lives on the entire original Cartesian residue scheme.
/-- An actual closed-fibre lift of the original line yields a genuinely
marked morphism whose whole original closed-fibre map is an isomorphism. -/
theorem exists_actualTrinion_markedRelativeLineMorphism_closedFibreIso
    (K : Type) [Field K] (ρ : Polynomial K →+* R) (hSurj : Function.Surjective (topPull F)) :
    ∃ a : X F ⟶ Line K R ρ, a ≫ toBase K R ρ = q F ∧
      (∀ i, σ F i ≫ a = originalRelativeMark K (basePoint K R ρ) i) ∧
      IsIso (actualBaseChangedRelativeMap a (toBase K R ρ) (r (R := R))) := by
  let T := k (R := R)
  obtain ⟨a,ha,hMarks,b,hb,hChart⟩ :=
    exists_actualTrinion_markedRelativeLineMorphism_with_residueFiniteChart F K ρ hSurj
  let g := toBase K R ρ
  let c := actualBaseChangedRelativeMap a g (r (R := R))
  let d := pullback.congrHom (show q F = a ≫ g from ha.symm)
    (rfl : r (R := R) = r (R := R))
  let ψ := (φ (R := R)).comp ρ
  let u := actualRelativeLine_affineBaseChangeIso ρ (φ (R := R))
  let v := b.inv ≫ d.hom ≫ c ≫ u.hom
  have hU : u.hom ≫ toBase K T ψ = pullback.snd g (r (R := R)) := by
    have h := actualRelativeLine_affineBaseChangeIso_inv_over ρ (φ (R := R))
    change u.inv ≫ pullback.snd g (r (R := R)) = toBase K T ψ at h
    rw [← h, u.hom_inv_id_assoc]
  have hDF : d.hom ≫ pullback.fst (a ≫ g) (r (R := R)) = f F := by
    simp [d,pullback.congrHom,f]
  have hDS : d.hom ≫ pullback.snd (a ≫ g) (r (R := R)) = p F := by
    change _ = pullback.snd (q F) (r (R := R))
    simp [d,pullback.congrHom]
  have hb' : b.hom ≫ toBase T T (ρ₀ (R := R)) = p F := hb
  have hVOver : v ≫ toBase K T ψ = toBase T T (ρ₀ (R := R)) := by
    simp only [v,c,Category.assoc,hU,actualBaseChangedRelativeMap_snd,hDS,
      ← hb',Iso.inv_hom_id_assoc]
  let i := u.inv ≫ pullback.fst g (r (R := R))
  let : IsClosedImmersion (r (R := R)) :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  let : IsClosedImmersion (pullback.fst g (r (R := R))) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback g (r (R := R))).flip inferInstance
  have hc : c ≫ pullback.fst g (r (R := R)) =
      pullback.fst (a ≫ g) (r (R := R)) ≫ a := actualBaseChangedRelativeMap_fst a g (r (R := R))
  have hdA : d.hom ≫ c ≫ pullback.fst g (r (R := R)) = f F ≫ a := by
    rw [hc, ← Category.assoc, hDF]
  have hVChart : j₀ (R := R) ≫ v = polynomialChart K T ψ false := by
    apply (cancel_mono i).mp
    calc
      _ = (j₀ (R := R) ≫ b.inv ≫ f F) ≫ a := by
        simp only [i,v,Category.assoc,u.hom_inv_id_assoc,hdA]
      _ = Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (φ (R := R)))) ≫
          polynomialChart K R ρ false := hChart
      _ = _ := (actualRelativeLine_affineBaseChangeIso_inv_chart ρ (φ (R := R)) false).symm
  have hV : v = (actualRelativeLine_sameGroundIso (ρ₀ (R := R)) ψ).hom := by
    refine actualRelativeLine_fieldMorphism_eq_sameGroundIso T ψ v hVOver ?_
    rw [polynomialChart_ground]
    change _ = sectionMorphism (Spec.map (CommRingCat.ofHom (C : T →+* Polynomial T))) _ ≫ _
    rw [actualPolynomialChart_sectionMorphism_X,Category.id_comp]
    exact hVChart
  let : IsIso v := hV.symm ▸ inferInstance
  let hComp : IsIso ((b.inv ≫ d.hom) ≫ c ≫ u.hom) := by
    simpa only [Category.assoc] using (inferInstanceAs (IsIso v))
  let hC : IsIso (c ≫ u.hom) := IsIso.of_isIso_comp_left (b.inv ≫ d.hom) _
  exact ⟨a,ha,hMarks,IsIso.of_isIso_comp_right c u.hom⟩

end WP.AlgebraicGeometry.MarkedCurves
