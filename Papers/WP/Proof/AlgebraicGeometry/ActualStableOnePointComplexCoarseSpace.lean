import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointAlgClosedValuativeModel
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassStableInvariants
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedPoleWeights
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassZChartRescaleReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCoarseTopology
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Topology.Homeomorph.Defs

/-! The complex coarse space of the original stable one-pointed genus-one curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Set Topology
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

/-- The original stable families over the complex point. -/
abbrev ComplexStableOnePointFamily := StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) 1 1

/-- Isomorphism classes of the original stable families over the complex point. -/
abbrev ComplexStableOnePointClass := Quotient (isIsomorphicSetoid ComplexStableOnePointFamily)

private abbrev classOf (F : ComplexStableOnePointFamily) : ComplexStableOnePointClass :=
  Quotient.mk (isIsomorphicSetoid ComplexStableOnePointFamily) F

private theorem puncturedShortCoefficients (p : NonzeroMarkedShortCoefficients)
    (I : Ideal ℂ) (hI : I.IsPrime) : ¬ (p.val.1 ∈ I ∧ p.val.2 ∈ I) := by
  rintro ⟨hA, hB⟩
  rcases p.property with h | h
  · exact hI.ne_top (I.eq_top_of_isUnit_mem hA (isUnit_iff_ne_zero.mpr h))
  · exact hI.ne_top (I.eq_top_of_isUnit_mem hB (isUnit_iff_ne_zero.mpr h))

/-- The short coefficients give the actual projective cubic with its marked point. -/
def complexStableOnePointOfCoefficients (p : NonzeroMarkedShortCoefficients) :
    ComplexStableOnePointFamily :=
  cubicStableMarkedCurveFamily ℂ p.val.1 p.val.2 (puncturedShortCoefficients p)

/-- The original marked isomorphism class of the short projective cubic. -/
def complexStableOnePointClassOfCoefficients (p : NonzeroMarkedShortCoefficients) :
    ComplexStableOnePointClass :=
  classOf (complexStableOnePointOfCoefficients p)

theorem complexStableOnePointClassOfCoefficients_surjective :
    Function.Surjective complexStableOnePointClassOfCoefficients := by
  intro c
  refine Quotient.inductionOn c ?_
  intro F
  obtain ⟨A, B, E, hBase, hMark, hAB⟩ :=
    exists_actualStableOnePointAlgClosed_puncturedMarkedShortModel F
  let p : NonzeroMarkedShortCoefficients := ⟨(A, B), hAB⟩
  let f : F ⟶ complexStableOnePointOfCoefficients p :=
    ⟨E, hBase, fun i => by
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hMark⟩
  exact ⟨p, Quotient.sound ⟨(asIso f).symm⟩⟩

/-- The original marked cubic classes are separated by the coarse projective coordinate. -/
theorem complexStableOnePointClassOfCoefficients_eq_iff
    (p q : NonzeroMarkedShortCoefficients) :
    complexStableOnePointClassOfCoefficients p = complexStableOnePointClassOfCoefficients q ↔
      markedShortCoefficientReadout p = markedShortCoefficientReadout q := by
  let F := complexStableOnePointOfCoefficients p
  let G := complexStableOnePointOfCoefficients q
  change classOf F = classOf G ↔
    markedShortCoarseReadout p.val.1 p.val.2 = markedShortCoarseReadout q.val.1 q.val.2
  have hIso : classOf F = classOf G ↔ Nonempty (F ⟶ G) :=
    Iff.trans ⟨Quotient.exact, Quotient.sound⟩ Groupoid.isIsomorphic_iff_nonempty_hom
  rw [hIso, markedShortCoarseReadout_eq_iff_rescale p.property q.property]
  constructor
  · rintro ⟨e⟩
    have e' : MarkedCubicIso ℂ p.val.1 p.val.2 q.val.1 q.val.2 := e
    obtain ⟨u, hA, hB, _, _⟩ := markedCubicIso_weight_of_localPoles e'
      (isUnit_iff_ne_zero.mpr (by norm_num)) (isUnit_iff_ne_zero.mpr (by norm_num))
    exact ⟨u, hA.symm, hB.symm⟩
  · rintro ⟨u, hA, hB⟩
    exact ⟨projectiveRescaleMarkedCubicIso u hA hB⟩

/-- The projective coordinate on isomorphism classes of the actual families. -/
def complexStableOnePointCoarseCoordinate (c : ComplexStableOnePointClass) : OnePoint ℂ :=
  markedShortCoefficientReadout (complexStableOnePointClassOfCoefficients_surjective c).choose

@[simp] theorem complexStableOnePointCoarseCoordinate_ofCoefficients
    (p : NonzeroMarkedShortCoefficients) :
    complexStableOnePointCoarseCoordinate (complexStableOnePointClassOfCoefficients p) =
      markedShortCoefficientReadout p :=
  (complexStableOnePointClassOfCoefficients_eq_iff _ _).mp
    (complexStableOnePointClassOfCoefficients_surjective _).choose_spec

/-- The original complex stable pointed curves have projective-line coarse points. -/
def complexStableOnePointCoarseEquiv : ComplexStableOnePointClass ≃ OnePoint ℂ :=
  Equiv.ofBijective complexStableOnePointCoarseCoordinate ⟨by
    intro c d h
    obtain ⟨p, rfl⟩ := complexStableOnePointClassOfCoefficients_surjective c
    obtain ⟨q, rfl⟩ := complexStableOnePointClassOfCoefficients_surjective d
    exact (complexStableOnePointClassOfCoefficients_eq_iff p q).mpr (by simpa only
      [complexStableOnePointCoarseCoordinate_ofCoefficients] using h), by
    intro z
    obtain ⟨p, hp⟩ := isQuotientMap_markedShortCoefficientReadout.surjective z
    exact ⟨complexStableOnePointClassOfCoefficients p,
      (complexStableOnePointCoarseCoordinate_ofCoefficients p).trans hp⟩⟩

/-- The quotient topology induced by the actual complex short coefficient charts. -/
instance : TopologicalSpace ComplexStableOnePointClass :=
  TopologicalSpace.coinduced complexStableOnePointClassOfCoefficients inferInstance

/-- The coarse coordinate is a homeomorphism for the original complex chart quotient. -/
def complexStableOnePointCoarseHomeomorph : ComplexStableOnePointClass ≃ₜ OnePoint ℂ :=
  complexStableOnePointCoarseEquiv.toHomeomorph (fun s => by
    change IsOpen ((complexStableOnePointCoarseCoordinate ∘
      complexStableOnePointClassOfCoefficients) ⁻¹' s) ↔ IsOpen s
    have h : complexStableOnePointCoarseCoordinate ∘ complexStableOnePointClassOfCoefficients =
        markedShortCoefficientReadout :=
      funext complexStableOnePointCoarseCoordinate_ofCoefficients
    rw [h]
    exact isQuotientMap_markedShortCoefficientReadout.isCoinducing.isOpen_preimage)

end WP.AlgebraicGeometry.MarkedCurves
