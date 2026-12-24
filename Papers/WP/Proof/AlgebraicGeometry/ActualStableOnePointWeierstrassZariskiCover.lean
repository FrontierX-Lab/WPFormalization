import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointWeierstrassZariskiChart
import Mathlib.AlgebraicGeometry.Cover.Open

/-! The genuine finite principal cover by actual marked short Weierstrass charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

variable {R : Type} [CommRing R]

private abbrev principalMap {x : PrimeSpectrum R}
    (index : ActualPrincipalNeighbourhoodIndex x.asIdeal) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (actualPrincipalNeighbourhoodRing x.asIdeal index)))

/-- An actual original principal neighborhood and its isomorphism with a marked short cubic. -/
structure ActualOnePointShortPrincipalChart
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) (x : PrimeSpectrum R) where
  index : ActualPrincipalNeighbourhoodIndex x.asIdeal
  A : actualPrincipalNeighbourhoodRing x.asIdeal index
  B : actualPrincipalNeighbourhoodRing x.asIdeal index
  e : (cartesianStableFamily F (principalMap index)).prestable.curve ≅
    projectiveCurve (actualPrincipalNeighbourhoodRing x.asIdeal index) A B
  «over» : e.hom ≫ toBase (actualPrincipalNeighbourhoodRing x.asIdeal index) A B =
    (cartesianStableFamily F (principalMap index)).prestable.projection
  marked : (cartesianStableFamily F (principalMap index)).prestable.marks 0 ≫
    e.hom = mark (actualPrincipalNeighbourhoodRing x.asIdeal index) A B
  punctured : IsUnit A ∨ IsUnit B

namespace ActualOnePointShortPrincipalChart

variable {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1} {x : PrimeSpectrum R}

/-- The actual coefficient ring on the original neighborhood. -/
abbrev ring (c : ActualOnePointShortPrincipalChart F x) :=
  actualPrincipalNeighbourhoodRing x.asIdeal c.index

/-- The chart's actual map into the original base. -/
def map (c : ActualOnePointShortPrincipalChart F x) :
    Spec (CommRingCat.of c.ring) ⟶ Spec (CommRingCat.of R) :=
  principalMap c.index

instance (c : ActualOnePointShortPrincipalChart F x) : IsOpenImmersion c.map :=
  IsOpenImmersion.of_isLocalization c.index.denominator

/-- The original point lies in the chart's actual open image. -/
theorem covers (c : ActualOnePointShortPrincipalChart F x) : x ∈ Set.range c.map := by
  change x ∈ Set.range (PrimeSpectrum.comap (algebraMap R c.ring))
  rw [PrimeSpectrum.localization_away_comap_range c.ring c.index.denominator]
  exact c.index.notMem

end ActualOnePointShortPrincipalChart

section Restriction

variable {S : Type} [CommRing S]
  {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1} {x : PrimeSpectrum R}

private def scalarMarkedIso (T S : Type) [CommRing T] [CommRing S] [Algebra T S] (A B : T) :
    let u := Spec.map (CommRingCat.ofHom (algebraMap T S))
    let a := algebraMap T S A
    let b := algebraMap T S B
    let q := toBase T A B
    let m : Fin 1 → _ := fun _ => mark T A B
    MarkedFamilyIso (toBase S a b) (pullback.snd q u)
      (fun _ => mark S a b) (cartesianMarks q u m (fun _ => mark_section T A B)) :=
  ⟨projectiveCurveBaseChange T S A B, projectiveCurveBaseChange_toBase T S A B,
    fun _ => projectiveCurveBaseChange_mark T S A B⟩

namespace ActualOnePointShortPrincipalChart

/-- The actual marked chart, after true scalar extension, identifies the Cartesian
pullback of the original stable family with the same short cubic over the new ring. -/
def restrictMarkedIso (c : ActualOnePointShortPrincipalChart F x) [Algebra c.ring S]
    (v : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))
    (hv : Spec.map (CommRingCat.ofHom (algebraMap c.ring S)) ≫ c.map = v) :
    let G := cartesianStableFamily F v
    let a := algebraMap c.ring S c.A
    let b := algebraMap c.ring S c.B
    MarkedFamilyIso G.prestable.projection (toBase S a b) G.prestable.marks
      (fun _ => mark S a b) := by
  subst v
  let P := cartesianStableFamily F c.map
  let u := Spec.map (CommRingCat.ofHom (algebraMap c.ring S))
  let e : MarkedFamilyIso P.prestable.projection (toBase c.ring c.A c.B) P.prestable.marks
      (fun _ => mark c.ring c.A c.B) := ⟨c.e, c.«over», fun i => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact c.marked⟩
  let EF := iteratedCartesianMarkedIso F.prestable.projection c.map u F.prestable.marks
    F.prestable.section_eq
  let EP := e.cartesian u P.prestable.section_eq (fun _ => mark_section c.ring c.A c.B)
  let EC := scalarMarkedIso c.ring S c.A c.B
  exact EF.symm.trans (EP.trans EC.symm)

end ActualOnePointShortPrincipalChart

end Restriction

variable [Algebra ℚ R] [IsNoetherianRing R]

/-- Every point in the original affine rational base has an actual marked short chart. -/
def actualOnePointShortPrincipalChart
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) (x : PrimeSpectrum R) :
    ActualOnePointShortPrincipalChart F x := by
  have h := exists_actualStableOnePointWeierstrassZariskiChart_atPrime F x
  exact Classical.choice <| by
    obtain ⟨i, A, B, e, he, hm, hU⟩ := h
    exact ⟨⟨i, A, B, e, he, hm, hU⟩⟩

/-- The marked short charts give a scheme-theoretic Zariski open cover of the original base. -/
def actualStableOnePointWeierstrassZariskiCover
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) :
    (Spec (CommRingCat.of R)).OpenCover where
  I₀ := PrimeSpectrum R
  X x := Spec (CommRingCat.of (actualOnePointShortPrincipalChart F x).ring)
  f x := (actualOnePointShortPrincipalChart F x).map
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun x => ⟨x, (actualOnePointShortPrincipalChart F x).covers⟩, inferInstance⟩

/-- The scheme-theoretic cover has a finite subcover by the same original marked charts. -/
theorem exists_actualStableOnePointWeierstrassFiniteZariskiCover
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) :
    ∃ (J : Type) (_ : Finite J) (x : J → PrimeSpectrum R)
      (c : ∀ j, ActualOnePointShortPrincipalChart F (x j)),
      ∀ y : PrimeSpectrum R, ∃ j, y ∈ Set.range (c j).map := by
  let U := actualStableOnePointWeierstrassZariskiCover F
  refine ⟨U.finiteSubcover.I₀, inferInstance, fun j => U.idx j.val,
    fun j => actualOnePointShortPrincipalChart F (U.idx j.val), ?_⟩
  intro y
  let j := U.finiteSubcover.idx y
  refine ⟨j, ?_⟩
  change y ∈ Set.range (U.finiteSubcover.f j)
  exact U.finiteSubcover.covers y

end WP.AlgebraicGeometry.MarkedCurves
