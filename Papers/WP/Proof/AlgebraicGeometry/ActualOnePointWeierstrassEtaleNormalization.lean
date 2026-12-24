import Papers.WP.Proof.AlgebraicGeometry.ActualWeierstrassUnitRootEtaleCover
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassZChartRescaleReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedProjectiveBaseChange
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian
import Mathlib.Tactic.NormNum

/-! Finite étale normalization of a genuine chart of the original stable
one-point family. The existence of that initial principal chart is separate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves
open WeierstrassProjective

private abbrev MarkedCubic (R : Type) [CommRing R] (A B A' B' : R) :=
  MarkedFamilyIso (toBase R A B) (toBase R A' B')
    (fun _ : Fin 1 => mark R A B) (fun _ : Fin 1 => mark R A' B')

/-- A genuine short cubic with a unit coefficient is marked-isomorphic to
a normalized cubic after an actual finite surjective étale extension. -/
theorem actualShortCubic_exists_normalizedEtale (R : Type) [CommRing R] [Algebra ℚ R]
    (A B : R) (h : IsUnit A ∨ IsUnit B) :
    ∃ (S : Type) (_ : CommRing S) (l : R →+* S) (A' B' : S),
      let w := Spec.map (CommRingCat.ofHom l)
      IsFinite w ∧ Etale w ∧ Surjective w ∧ (A' = 1 ∨ B' = 1) ∧
        Nonempty (MarkedCubic S (l A) (l B) A' B') := by
  rcases h with hA | hB
  · let S := actualWeierstrassUnitRootRing hA.unit 3
    let l := algebraMap R S
    let u := actualWeierstrassUnitRoot hA.unit 3
    let B' := (u : S) ^ 6 * l B
    have h₀ : (u : S) ^ 4 * l A = 1 := by
      calc
        _ = (u : S) ^ 4 * l (hA.unit : R) :=
          congrArg (fun c : R => (u : S) ^ 4 * l c) (IsUnit.unit_spec hA).symm
        _ = 1 := actualWeierstrassUnitRoot_weightedCoefficient hA.unit 3
    have hQ : IsUnit (4 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
    have h₄ : IsUnit ((3 + 1 : ℕ) : R) := by
      simpa only [Nat.reduceAdd, Nat.cast_ofNat, map_ofNat] using hQ.map (algebraMap ℚ R)
    obtain ⟨hf, he, hs⟩ := actualWeierstrassUnitRootCover hA.unit 3 h₄
    exact ⟨S, inferInstance, l, 1, B', hf, he, hs, Or.inl rfl,
      ⟨projectiveRescaleMarkedCubicIso u h₀ rfl⟩⟩
  · let S := actualWeierstrassUnitRootRing hB.unit 5
    let l := algebraMap R S
    let u := actualWeierstrassUnitRoot hB.unit 5
    let A' := (u : S) ^ 4 * l A
    have h₀ : (u : S) ^ 6 * l B = 1 := by
      calc
        _ = (u : S) ^ 6 * l (hB.unit : R) :=
          congrArg (fun c : R => (u : S) ^ 6 * l c) (IsUnit.unit_spec hB).symm
        _ = 1 := actualWeierstrassUnitRoot_weightedCoefficient hB.unit 5
    have hQ : IsUnit (6 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
    have h₆ : IsUnit ((5 + 1 : ℕ) : R) := by
      simpa only [Nat.reduceAdd, Nat.cast_ofNat, map_ofNat] using hQ.map (algebraMap ℚ R)
    obtain ⟨hf, he, hs⟩ := actualWeierstrassUnitRootCover hB.unit 5 h₆
    exact ⟨S, inferInstance, l, A', 1, hf, he, hs, Or.inr rfl,
      ⟨projectiveRescaleMarkedCubicIso u rfl h₀⟩⟩

/-- The étale normalization preserves the same first marked family. The
only original moduli input is its actual marked short chart through x. -/
theorem actualStableOnePoint_exists_normalizedEtale_of_shortChart
    {R A : Type} [CommRing R] [CommRing A] [Algebra ℚ A]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1)
    (x : PrimeSpectrum R) (j : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R))
    [Etale j] (hx : x ∈ Set.range j) (a b : A) (hUnit : IsUnit a ∨ IsUnit b)
    (E : let G := cartesianStableFamily F j
      MarkedFamilyIso G.prestable.projection (toBase A a b) G.prestable.marks
        (fun _ => mark A a b)) :
    ∃ (S : Type) (_ : CommRing S) (v : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))
      (A' B' : S), Etale v ∧ x ∈ Set.range v ∧ (A' = 1 ∨ B' = 1) ∧
        let H := cartesianStableFamily F v
        Nonempty (MarkedFamilyIso H.prestable.projection (toBase S A' B')
          H.prestable.marks (fun _ => mark S A' B')) := by
  obtain ⟨S, hS, l, A', B', _, he, hs, hNorm, ⟨N⟩⟩ :=
    actualShortCubic_exists_normalizedEtale A a b hUnit
  let : CommRing S := hS
  let : Algebra A S := l.toAlgebra
  let w := Spec.map (CommRingCat.ofHom l)
  let : Etale w := he
  obtain ⟨y, hy⟩ := hx
  obtain ⟨z, hz⟩ := hs.surj y
  have hz' : x ∈ Set.range (w ≫ j) := ⟨z, by
    change j (w z) = x
    rw [hz, hy]⟩
  let G := cartesianStableFamily F j
  let M := E.cartesian w G.prestable.section_eq (fun _ => mark_section A a b)
  let D := iteratedCartesianMarkedIso F.prestable.projection j w F.prestable.marks
    F.prestable.section_eq
  let C : MarkedFamilyIso (n := 1) (toBase S (l a) (l b)) (pullback.snd (toBase A a b) w)
      (fun _ => mark S (l a) (l b))
      (cartesianMarks (toBase A a b) w (fun _ : Fin 1 => mark A a b)
        (fun _ => mark_section A a b)) :=
    ⟨projectiveCurveBaseChange A S a b, projectiveCurveBaseChange_toBase A S a b,
      fun _ => projectiveCurveBaseChange_mark A S a b⟩
  exact ⟨S, hS, w ≫ j, A', B', inferInstance, hz', hNorm,
    ⟨D.symm.trans (M.trans (C.symm.trans N))⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
