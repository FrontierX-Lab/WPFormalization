import Papers.WP.Proof.AlgebraicGeometry.ActualBaseFirstMarkedComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassBaseFirstScalarIso
import Papers.WP.Proof.AlgebraicGeometry.ActualPrincipalNeighbourhoodPrimeLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointNoetherianMarkedShortModel
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIsoAffineTransitionDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveFinitePresentation
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.RingTheory.Localization.Submodule

/-! The actual short marked models exist Zariski locally on the original Noetherian affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

variable {R : Type} [CommRing R] [Algebra ℚ R] [IsNoetherianRing R]

set_option maxHeartbeats 3200000 in
-- Both inverse maps and the equality of original markings descend to one principal open.
/-- Every point of the original Noetherian rational affine base has an actual principal neighborhood
on which the original stable marked family is a punctured short Weierstrass family. -/
theorem exists_actualStableOnePointWeierstrassZariskiChart_atPrime
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) (x : PrimeSpectrum R) :
    ∃ (i : ActualPrincipalNeighbourhoodIndex x.asIdeal)
      (A B : actualPrincipalNeighbourhoodRing x.asIdeal i),
      let R' := actualPrincipalNeighbourhoodRing x.asIdeal i
      let v := Spec.map (CommRingCat.ofHom (algebraMap R R'))
      let F' := cartesianStableFamily F v
      ∃ e : F'.prestable.curve ≅ projectiveCurve R' A B,
        e.hom ≫ toBase R' A B = F'.prestable.projection ∧
        F'.prestable.marks 0 ≫ e.hom = mark R' A B ∧ (IsUnit A ∨ IsUnit B) := by
  let p := x.asIdeal
  let : p.IsPrime := x.isPrime
  let Rₓ := Localization.AtPrime p
  let u := Spec.map (CommRingCat.ofHom (algebraMap R Rₓ))
  let : Algebra ℚ Rₓ := ((algebraMap R Rₓ).comp (algebraMap ℚ R)).toAlgebra
  let : IsNoetherianRing Rₓ := inferInstanceAs (IsNoetherianRing (Localization p.primeCompl))
  let Fₓ := cartesianStableFamily F u
  obtain ⟨a, b, e, he, hem, hUnit⟩ :=
    exists_actualStableOnePointNoetherian_puncturedMarkedShortModel (R := Rₓ) Fₓ
  obtain ⟨i, A, B, ha, hb, hUnit'⟩ :=
    exists_actualPrincipalNeighbourhood_puncturedCoefficientLift p a b hUnit
  let Rᵢ := actualPrincipalNeighbourhoodRing p i
  let : IsNoetherianRing Rᵢ :=
    inferInstanceAs (IsNoetherianRing (Localization (Submonoid.powers i.denominator)))
  let : Algebra Rᵢ Rₓ := (actualPrincipalNeighbourhoodRingToLocal p i).toAlgebra
  have ha' : a = algebraMap Rᵢ Rₓ A := ha.symm
  have hb' : b = algebraMap Rᵢ Rₓ B := hb.symm
  clear ha hb
  subst a
  subst b
  let D := actualPrincipalNeighbourhoodDiagram p
  let C := actualPrincipalNeighbourhoodCone p
  let t := actualPrincipalNeighbourhoodToBase p
  let q := F.prestable.projection
  let σ := F.prestable.marks (0 : Fin 1)
  let σ_eq := F.prestable.section_eq 0
  let j := op i
  let C₀ := Over.forget j ⋙ D
  let b₀ : C₀ ⟶ (Functor.const (Over j)).obj (D.obj j) := {
    app := fun k => D.map k.hom
    naturality := fun a b f => by
      change D.map f.left ≫ D.map b.hom = D.map a.hom ≫ 𝟙 (D.obj j)
      rw [← D.map_comp, Over.w f, Category.comp_id] }
  let L := C.whisker (Over.forget j)
  let hL := (Functor.Initial.isLimitWhiskerEquiv (Over.forget j) C).symm
    (actualPrincipalNeighbourhoodCone_isLimit p)
  let v := t.app j
  let w : Spec (CommRingCat.of Rₓ) ⟶ Spec (CommRingCat.of Rᵢ) := C.π.app j
  have hComp (k : Over j) : L.π.app k ≫ b₀.app k = w := C.w k.hom
  let pX := pullback.fst v q
  let sX := actualScalarSection v q σ σ_eq
  let pY := toBase Rᵢ A B
  let sY := mark Rᵢ A B
  let : IsLocallyNoetherian (D.obj j) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of Rᵢ)))
  let : IsProper q := F.prestable.proper
  let : LocallyOfFinitePresentation q := F.prestable.lfp
  let : IsProper pX := inferInstanceAs (IsProper (pullback.fst v q))
  let : IsProper pY := toBase_isProper Rᵢ A B
  let : LocallyOfFinitePresentation pX := inferInstance
  let : LocallyOfFinitePresentation pY := toBase_locallyOfFinitePresentation Rᵢ A B
  let hVu : w ≫ v = u := actualPrincipalNeighbourhoodCone_toBase p j
  let S₀ := actualBaseFirstPastedIso v w q u hVu
  let EX : pullback w pX ≅ Fₓ.prestable.curve := S₀ ≪≫ actualBaseFirstStableFamilyIso u F
  let EY : projectiveCurve Rₓ (algebraMap Rᵢ Rₓ A) (algebraMap Rᵢ Rₓ B) ≅ pullback w pY :=
    projectiveCurveBaseChangeBaseFirst Rᵢ Rₓ A B
  have hXBase : EX.hom ≫ Fₓ.prestable.projection = pullback.fst w pX := by
    rw [Iso.trans_hom, Category.assoc, actualBaseFirstStableFamilyIso_over,
      actualBaseFirstPastedIso_fst]
  have hXMark : actualScalarSection w pX sX (actualScalarSection_fst v q σ σ_eq) ≫ EX.hom =
      Fₓ.prestable.marks 0 := by
    rw [Iso.trans_hom, ← Category.assoc, actualBaseFirstPastedIso_mark,
      actualBaseFirstStableFamilyIso_mark]
  have hYBase : EY.hom ≫ pullback.fst w pY =
      toBase Rₓ (algebraMap Rᵢ Rₓ A) (algebraMap Rᵢ Rₓ B) :=
    projectiveCurveBaseChangeBaseFirst_fst Rᵢ Rₓ A B
  have hYMark : mark Rₓ (algebraMap Rᵢ Rₓ A) (algebraMap Rᵢ Rₓ B) ≫ EY.hom =
      actualScalarSection w pY sY (mark_section Rᵢ A B) :=
    projectiveCurveBaseChangeBaseFirst_mark Rᵢ Rₓ A B
  let E := EX ≪≫ e ≪≫ EY
  have hE : E.hom ≫ pullback.fst w pY = pullback.fst w pX := by
    change (EX.hom ≫ e.hom ≫ EY.hom) ≫ pullback.fst w pY = _
    rw [Category.assoc, Category.assoc, hYBase]
    exact (congrArg (EX.hom ≫ ·) he).trans hXBase
  have hMark : ∀ _ : PUnit,
      actualScalarSection w pX sX (actualScalarSection_fst v q σ σ_eq) ≫ E.hom =
        actualScalarSection w pY sY (mark_section Rᵢ A B) := by
    intro _
    change actualScalarSection w pX sX (actualScalarSection_fst v q σ σ_eq) ≫
      EX.hom ≫ e.hom ≫ EY.hom = _
    rw [← Category.assoc, ← Category.assoc, hXMark, hem]
    exact hYMark
  let : ∀ k : Over j, IsLocallyNoetherian (C₀.obj k) := fun k => by
    let T := actualPrincipalNeighbourhoodRing p k.left.unop
    change IsLocallyNoetherian (Spec (CommRingCat.of T))
    let : IsNoetherianRing (Localization (Submonoid.powers k.left.unop.denominator)) :=
      inferInstance
    infer_instance
  let : ∀ k : Over j, CompactSpace ↥(C₀.obj k) :=
    fun k => inferInstanceAs (CompactSpace ↥(D.obj k.left))
  let : ∀ {k l : Over j} (f : k ⟶ l), IsAffineHom (C₀.map f) :=
    fun f => inferInstanceAs (IsAffineHom (D.map f.left))
  let : ∀ k : Over j, QuasiSeparatedSpace ↥(C₀.obj k) := fun _ => inferInstance
  obtain ⟨k, e', he', hMark'⟩ := exists_actualMarkedIso_at_affineTransitionStage
    C₀ b₀ pX pY L w hComp hL
    (fun _ : PUnit => sX) (fun _ => actualScalarSection_fst v q σ σ_eq)
    (fun _ : PUnit => sY) (fun _ => mark_section Rᵢ A B) E hE hMark
  let Rₖ := actualPrincipalNeighbourhoodRing p k.left.unop
  let ρ := actualPrincipalNeighbourhoodRingMap p k.hom.unop
  let : Algebra Rᵢ Rₖ := ρ.toAlgebra
  let v' := t.app k.left
  have hv' : b₀.app k ≫ v = v' := by
    let tⱼ : D.obj j ⟶ Spec (CommRingCat.of R) := t.app j
    let tₖ : D.obj k.left ⟶ Spec (CommRingCat.of R) := t.app k.left
    have hn : D.map k.hom ≫ tⱼ = tₖ ≫ 𝟙 (Spec (CommRingCat.of R)) :=
      t.naturality k.hom
    change D.map k.hom ≫ tⱼ = tₖ
    exact hn.trans (Category.comp_id tₖ)
  let G := cartesianStableFamily F v'
  let S' := actualBaseFirstPastedIso v (b₀.app k) q v' hv'
  let EX' : pullback (b₀.app k) pX ≅ G.prestable.curve := S' ≪≫ actualBaseFirstStableFamilyIso v' F
  let A' := ρ A
  let B' := ρ B
  let EY' : projectiveCurve Rₖ A' B' ≅ pullback (b₀.app k) pY :=
    projectiveCurveBaseChangeBaseFirst Rᵢ Rₖ A B
  have hEX' : EX'.hom ≫ G.prestable.projection = pullback.fst (b₀.app k) pX := by
    rw [Iso.trans_hom, Category.assoc, actualBaseFirstStableFamilyIso_over,
      actualBaseFirstPastedIso_fst]
  have hEXmark : actualScalarSection (b₀.app k) pX sX
      (actualScalarSection_fst v q σ σ_eq) ≫ EX'.hom = G.prestable.marks 0 := by
    rw [Iso.trans_hom, ← Category.assoc, actualBaseFirstPastedIso_mark,
      actualBaseFirstStableFamilyIso_mark]
  have hEY' : EY'.hom ≫ pullback.fst (b₀.app k) pY = toBase Rₖ A' B' :=
    projectiveCurveBaseChangeBaseFirst_fst Rᵢ Rₖ A B
  have hEYmark : mark Rₖ A' B' ≫ EY'.hom =
      actualScalarSection (b₀.app k) pY sY (mark_section Rᵢ A B) :=
    projectiveCurveBaseChangeBaseFirst_mark Rᵢ Rₖ A B
  refine ⟨k.left.unop, A', B', EX'.symm ≪≫ e' ≪≫ EY'.symm, ?_, ?_,
    hUnit'.imp (IsUnit.map ρ) (IsUnit.map ρ)⟩
  · change (EX'.inv ≫ e'.hom ≫ EY'.inv) ≫ toBase Rₖ A' B' = G.prestable.projection
    rw [Category.assoc, Category.assoc, ← hEY', Iso.inv_hom_id_assoc, he', ← hEX',
      Iso.inv_hom_id_assoc]
  · change G.prestable.marks 0 ≫ EX'.inv ≫ e'.hom ≫ EY'.inv = mark Rₖ A' B'
    rw [← hEXmark, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, hMark' PUnit.unit,
      ← hEYmark, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves
