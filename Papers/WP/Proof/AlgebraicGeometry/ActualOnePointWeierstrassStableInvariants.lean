import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassPrestableInvariants
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassBoundaryNodalOverField
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedPoleWeights

/-! Stability of the actual pointed Weierstrass family on its punctured coefficient charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type) [CommRing R] [Algebra ℚ R] (A B : R)

private theorem fieldCharZero (K : Type) [Field K] [Algebra R K] : CharZero K :=
  charZero_of_injective_ringHom ((algebraMap R K).comp (algebraMap ℚ R)).injective

omit [Algebra ℚ R] in
private theorem coefficientNonzero (h : ∃ u v : R, u * A + v * B = 1)
    (K : Type) [Field K] [Algebra R K] :
    algebraMap R K A ≠ 0 ∨ algebraMap R K B ≠ 0 := by
  obtain ⟨u, v, huv⟩ := h
  by_contra! hAB
  have hOne := congrArg (algebraMap R K) huv
  simp only [map_add, map_mul, map_one, hAB.1, hAB.2, mul_zero, add_zero, zero_ne_one] at hOne

/-- The original punctured coefficient charts carry the genuine stable short
cubic, with the same marked section in every Cartesian fibre. -/
def cubicStableMarkedCurveFamily_of_geometricNodal (h : ∃ u v : R, u * A + v * B = 1)
    (hn : ∀ (E : Type) [Field E] [Algebra R E],
      AtWorstNodal (toBase E (algebraMap R E A) (algebraMap R E B))) :
    StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1 where
  prestable := cubicPointedPrestable R A B hn
  stable := by
    intro K _ _ y
    obtain ⟨f, rfl⟩ := Spec.map_surjective y
    let : Algebra R K := f.hom.toAlgebra
    let : CharZero K := fieldCharZero R K
    let a := algebraMap R K A
    let b := algebraMap R K B
    let P := cubicPointedPrestable R A B hn
    let e := projectiveCurveBaseChange R K A B
    let : Finite (MarkedFamilyIso (toBase K a b) (toBase K a b)
        (fun _ : Fin 1 => mark K a b) (fun _ : Fin 1 => mark K a b)) :=
      markedCubicIso_finite_of_localPoles K a b (coefficientNonzero R A B h K)
    have he : MarkedFamilyIso (toBase K a b) (pullback.snd P.projection (Spec.map f))
        (fun _ : Fin 1 => mark K a b) (fibreMarks P (Spec.map f)) :=
      ⟨e, projectiveCurveBaseChange_toBase R K A B,
        fun _ => projectiveCurveBaseChange_mark R K A B⟩
    exact Finite.of_injective he.automorphismEquiv.symm he.automorphismEquiv.symm.injective

omit [Algebra ℚ R] in
/-- The condition that no prime contains both coefficients gives an actual
unimodular pair on the original affine base. -/
theorem coefficientUnimodular_of_punctured
    (h : ∀ I : Ideal R, I.IsPrime → ¬ (A ∈ I ∧ B ∈ I)) :
    ∃ u v : R, u * A + v * B = 1 := by
  let I := Ideal.span {A, B}
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I hne
    exact h J hJ.isPrime ⟨hIJ (Ideal.subset_span (Set.mem_insert _ _)),
      hIJ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
  apply Ideal.mem_span_pair.mp
  change (1 : R) ∈ I
  rw [hI]
  exact Submodule.mem_top

/-- The original short Weierstrass curve is a genuine stable family on every
affine punctured coefficient chart over the rationals. -/
def cubicStableMarkedCurveFamily
    (h : ∀ I : Ideal R, I.IsPrime → ¬ (A ∈ I ∧ B ∈ I)) :
    StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1 :=
  cubicStableMarkedCurveFamily_of_geometricNodal R A B (coefficientUnimodular_of_punctured R A B h)
    (fun K _ _ =>
      let : CharZero K := fieldCharZero R K
      projectiveCurve_atWorstNodal_of_ne_pair_zero_overField K _ _
        (coefficientNonzero R A B (coefficientUnimodular_of_punctured R A B h) K))

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
