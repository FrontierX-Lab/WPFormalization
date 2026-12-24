import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointCommonShortSchemeChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableShortCubicDiagonalRepresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedIsomorphismSheafCongr

/-! The finite unramified local representatives of the original marked diagonal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

variable {S : Scheme.{0}} (F G : StableMarkedCurveFamily S 1 1)

/-- An actual open representative for the original stable marked isomorphisms at a base point. -/
structure ActualStableOnePointDiagonalOpenChart (z : S) where
  base : Scheme.{0}
  arrow : base ⟶ S
  openImmersion : IsOpenImmersion arrow
  covers : z ∈ Set.range arrow
  representative : Over base
  points : yoneda.obj representative ≅
    (Over.map arrow).op ⋙ (actualStableMarkedIsomorphismZariskiSheaf F G).obj
  finite : IsFinite representative.hom
  unramified : FormallyUnramified representative.hom

private theorem punctured_of_unit {R : Type} [CommRing R] {A B : R}
    (h : IsUnit A ∨ IsUnit B) (I : Ideal R) (hI : I.IsPrime) : ¬ (A ∈ I ∧ B ∈ I) := by
  rintro ⟨hA, hB⟩
  exact h.elim (fun u => hI.ne_top (I.eq_top_of_isUnit_mem hA u))
    (fun u => hI.ne_top (I.eq_top_of_isUnit_mem hB u))

private theorem coefficientUnit {R : Type} [CommRing R] [Algebra ℂ R] (d : ℕ)
    (hd : (d : ℂ) ≠ 0) : IsUnit (d : R) := by
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hd).map (algebraMap ℂ R)

private theorem actualStableOnePointDiagonalOpenChart_nonempty
    (p : S ⟶ Spec (CommRingCat.of ℂ)) (z : S) :
    Nonempty (ActualStableOnePointDiagonalOpenChart F G z) := by
  obtain ⟨R, hR, hC, j, A, B, A', B', hj, hz, _, hAB, hA'B', ⟨E⟩, ⟨E'⟩⟩ :=
    exists_actualStableOnePointCommonShortSchemeChart p F G z
  let : CommRing R := hR
  let : Algebra ℂ R := hC
  let : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  let h := punctured_of_unit hAB
  let h' := punctured_of_unit hA'B'
  let F' := cartesianStableFamily F j
  let G' := cartesianStableFamily G j
  let C := cubicStableMarkedCurveFamily R A B h
  let C' := cubicStableMarkedCurveFamily R A' B' h'
  let eF : F' ≅ C := (Groupoid.isoEquivHom F' C).symm E
  let eG : G' ≅ C' := (Groupoid.isoEquivHom G' C').symm E'
  let X := Over.mk (actualMarkedCubicIsomorphismStructure A B A' B')
  have h₂ : IsUnit (2 : R) := by
    simpa only [Nat.cast_ofNat] using coefficientUnit (R := R) 2 (by norm_num)
  have h₃ : IsUnit (3 : R) := by
    simpa only [Nat.cast_ofNat] using coefficientUnit (R := R) 3 (by norm_num)
  have h₁₂ : IsUnit (12 : R) := by
    simpa only [Nat.cast_ofNat] using coefficientUnit (R := R) 12 (by norm_num)
  have hX := actualMarkedCubicIsomorphismStructure_finite_formallyUnramified A B A' B' h h' h₁₂
  let eX := (actualStableShortCubicDiagonal_representable A B A' B' h h' h₂ h₃).toIso
  refine ⟨⟨_, j, hj, hz, X, ?_, hX.1, hX.2⟩⟩
  exact eX ≪≫ (actualStableMarkedIsomorphismZariskiSheaf_congr eF eG).symm ≪≫
    (actualStableMarkedIsomorphismZariskiSheaf_cartesian F G j).symm

/-- Around every point of the original complex base, the original two marked families give the
actual finite unramified short-Weierstrass isomorphism scheme. -/
def actualStableOnePointDiagonalOpenChart (p : S ⟶ Spec (CommRingCat.of ℂ)) (z : S) :
    ActualStableOnePointDiagonalOpenChart F G z :=
  Classical.choice (actualStableOnePointDiagonalOpenChart_nonempty F G p z)

end WP.AlgebraicGeometry.MarkedCurves
