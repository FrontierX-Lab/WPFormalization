import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointWeierstrassArbitraryAffineCover
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassEtaleNormalization

/-! Actual finite étale normalizations of the original stable family's principal short charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

/-- Every point lies under an actual étale chart on which the original marked
stable family is a true normalized short Weierstrass cubic. -/
theorem exists_actualStableOnePoint_normalizedEtaleChart_atPoint
    {R : Type} [CommRing R] [Algebra ℂ R]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) (x : PrimeSpectrum R) :
    ∃ (S : Type) (_ : CommRing S) (v : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))
      (A B : S), Etale v ∧ x ∈ Set.range v ∧ (A = 1 ∨ B = 1) ∧
      let G := cartesianStableFamily F v
      Nonempty (MarkedFamilyIso G.prestable.projection (toBase S A B) G.prestable.marks
        (fun _ => mark S A B)) := by
  obtain ⟨c⟩ := exists_actualStableOnePointWeierstrassArbitraryAffineChart F x
  let : Algebra ℚ c.ring := ((algebraMap R c.ring).comp
    ((algebraMap ℂ R).comp (algebraMap ℚ ℂ))).toAlgebra
  let G := cartesianStableFamily F c.map
  let E : MarkedFamilyIso G.prestable.projection (toBase c.ring c.A c.B) G.prestable.marks
      (fun _ : Fin 1 => mark c.ring c.A c.B) :=
    ⟨c.e, c.over, fun j => by
      have h : j = 0 := Subsingleton.elim _ _
      subst j
      exact c.marked⟩
  exact actualStableOnePoint_exists_normalizedEtale_of_shortChart
    F x c.map c.covers c.A c.B c.punctured E

end WP.AlgebraicGeometry.MarkedCurves
