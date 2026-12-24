import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointNormalizedEtaleCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassStableInvariants
import Mathlib.AlgebraicGeometry.Sites.Etale

/-! The true étale pullbacks of every original stable (1,1) family come
from the two fixed normalized short Weierstrass affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves
open WeierstrassProjective

private abbrev A (b : Bool) : Polynomial ℂ := if b then 1 else X
private abbrev B (b : Bool) : Polynomial ℂ := if b then X else 1

/-- The original normalized parameter line has its usual complex ground morphism. -/
abbrev actualOnePointNormalizedChartGround :
    Spec (CommRingCat.of (Polynomial ℂ)) ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))

/-- The original two fixed atlas families, with a genuine stable projective
cubic and its infinity mark over the indicated affine parameter line. -/
def actualOnePointFixedNormalizedEtaleChart (b : Bool) :
    StableMarkedCurveFamily (Spec (CommRingCat.of (Polynomial ℂ))) 1 1 := by
  let : Algebra ℚ (Polynomial ℂ) := ((algebraMap ℂ (Polynomial ℂ)).comp
    (algebraMap ℚ ℂ)).toAlgebra
  exact cubicStableMarkedCurveFamily (Polynomial ℂ) (A b) (B b) (by
    cases b with
    | false =>
      intro I hI h
      exact hI.one_notMem h.2
    | true =>
      intro I hI h
      exact hI.one_notMem h.1)

private theorem scalarCoefficients {S : Type} [CommRing S] (i : ℂ →+* S)
    (a b : S) (h : a = 1 ∨ b = 1) :
    ∃ (side : Bool) (c : S),
      Polynomial.eval₂RingHom i c (A side) = a ∧ Polynomial.eval₂RingHom i c (B side) = b := by
  rcases h with h | h
  · subst a
    exact ⟨true, b, by simp [A], by simp [B]⟩
  · subst b
    exact ⟨false, a, by simp [A], by simp [B]⟩

private theorem normalizedAtPoint
    {R : Type} [CommRing R] [Algebra ℂ R]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) (x : PrimeSpectrum R) :
    ∃ (S : Type) (_ : CommRing S) (v : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)),
      Etale v ∧ x ∈ Set.range v ∧
      ∃ (b : Bool) (w : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of (Polynomial ℂ))),
        w ≫ actualOnePointNormalizedChartGround =
          v ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) ∧
        Nonempty (cartesianStableFamily F v ≅
          cartesianStableFamily (actualOnePointFixedNormalizedEtaleChart b) w) := by
  obtain ⟨S, hS, v, a, b, hv, hx, hNorm, ⟨E⟩⟩ :=
    exists_actualStableOnePoint_normalizedEtaleChart_atPoint F x
  let : CommRing S := hS
  obtain ⟨l, rfl⟩ := Spec.map_surjective v
  let i := l.hom.comp (algebraMap ℂ R)
  obtain ⟨side, c, ha, hb⟩ := scalarCoefficients i a b hNorm
  let q := Polynomial.eval₂RingHom i c
  let : Algebra (Polynomial ℂ) S := q.toAlgebra
  let w := Spec.map (CommRingCat.ofHom q)
  have hGround : w ≫ actualOnePointNormalizedChartGround =
      Spec.map l ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
    change Spec.map (CommRingCat.ofHom q) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))) = _
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    change q.comp (algebraMap ℂ (Polynomial ℂ)) = i
    rw [Polynomial.algebraMap_eq]
    exact Polynomial.eval₂RingHom_comp_C i c
  let G := actualOnePointFixedNormalizedEtaleChart side
  let G' := cartesianStableFamily G w
  have C : MarkedFamilyIso (toBase S (q (A side)) (q (B side))) G'.prestable.projection
      (fun _ : Fin 1 => mark S (q (A side)) (q (B side))) G'.prestable.marks :=
    ⟨projectiveCurveBaseChange (Polynomial ℂ) S (A side) (B side),
      projectiveCurveBaseChange_toBase (Polynomial ℂ) S (A side) (B side),
      fun _ => projectiveCurveBaseChange_mark (Polynomial ℂ) S (A side) (B side)⟩
  have Ca : q (A side) = a := ha
  have Cb : q (B side) = b := hb
  rw [Ca, Cb] at C
  let H : cartesianStableFamily F (Spec.map l) ⟶ G' := E.trans C
  exact ⟨S, hS, Spec.map l, hv, hx, side, w, hGround, ⟨asIso H⟩⟩

/-- The two fixed normalized charts cover the groupoid of original
stable one-pointed genus-one families in the actual scheme étale site. -/
theorem exists_actualStableOnePoint_fixedNormalizedEtaleCover
    {R : Type} [CommRing R] [Algebra ℂ R]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) :
    ∃ U : Scheme.Cover.{0, 0} Scheme.etalePrecoverage (Spec (CommRingCat.of R)),
      ∀ i : U.I₀, ∃ (b : Bool) (w : U.X i ⟶ Spec (CommRingCat.of (Polynomial ℂ))),
        w ≫ actualOnePointNormalizedChartGround =
          U.f i ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) ∧
        Nonempty (cartesianStableFamily F (U.f i) ≅
          cartesianStableFamily (actualOnePointFixedNormalizedEtaleChart b) w) := by
  classical
  choose S hS v hv hx b w hw e using fun x : PrimeSpectrum R => normalizedAtPoint F x
  let Z (x : PrimeSpectrum R) : Scheme := Spec (@CommRingCat.of (S x) (hS x))
  let U : Scheme.Cover.{0, 0} Scheme.etalePrecoverage (Spec (CommRingCat.of R)) :=
    Scheme.Cover.mkOfCovers (P := @Etale) (PrimeSpectrum R) Z v
      (fun x => ⟨x, (hx x).choose, (hx x).choose_spec⟩) hv
  exact ⟨U, fun x => ⟨b x, w x, hw x, e x⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
