import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeGlobal
import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeDefect

/-! A sum of signed local orders computed from the cohomology of two sheaves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SignedDegree

open Module LinearMap

open WP.AlgebraicGeometry.AffineH1 Opposite

variable {K : Type} [Field K] {X : Scheme.{0}} {m : ℕ}
    {F G : TopCat.Sheaf (ModuleCat.{0} K) X} {V : X.Opens} {U : Fin m → X.Opens}

namespace Identification

variable (E : Identification F G V)

/-- Local data for writing a meromorphic section as a quotient on one open.
The denominator measures its poles and the numerator its zeros. -/
structure Presentation (W : X.Opens) (d : ℤ) where
  denominator : Sec F W →ₗ[K] Sec F W
  numerator : Sec F W →ₗ[K] Sec G W
  a : ℕ
  b : ℕ
  poles : Defect denominator a
  zeros : Defect numerator b
  order : (b : ℤ) - a = d
  agrees : ∀ {T : X.Opens} (h : T ≤ V) (l : T ≤ W) (x : Sec F W),
    E.equiv h (cut F l (denominator x)) = cut G l (numerator x)

/-- On a cover with regular pairwise intersections, the total signed order is
the difference between the two Euler characteristics in degrees zero and one. -/
theorem sum (h : iSup U = ⊤) (hU : ∀ i j, i ≠ j → U i ⊓ U j ≤ V)
    (d : Fin m → ℤ) (L : ∀ i, E.Presentation (U i) (d i))
    [FiniteDimensional K (Sec F ⊤)] [FiniteDimensional K (OpenCoverLinearCechH1 F U)]
    [FiniteDimensional K (Sec G ⊤)] [FiniteDimensional K (OpenCoverLinearCechH1 G U)] :
    ∑ i, d i = (finrank K (Sec G ⊤) : ℤ) - finrank K (OpenCoverLinearCechH1 G U) -
      ((finrank K (Sec F ⊤) : ℤ) - finrank K (OpenCoverLinearCechH1 F U)) := by
  let f := piMap fun i => (L i).denominator
  let g := piMap fun i => (L i).numerator
  let D := openCoverZeroLinearDifferential F U
  let B := openCoverZeroLinearDifferential G U
  have ht (x : ∀ i, Sec F (U i)) : E.compareCycles hU (D (f x)) = B (g x) := by
    apply Subtype.ext
    funext i j
    by_cases hij : i = j
    · subst j
      have diag (z : openCoverOneCocycleSubmodule G U) : z.val i i = 0 := by
        have ha := z.property i i i (U i ⊓ U i) inf_le_left inf_le_left inf_le_left
        change cut G (le_refl _) (z.val i i) + cut G (le_refl _) (z.val i i) =
          cut G (le_refl _) (z.val i i) at ha
        have he : cut G (le_refl _) (z.val i i) = z.val i i := by
          change G.obj.map (𝟙 (op (U i ⊓ U i))) _ = _
          rw [G.obj.map_id]
          rfl
        rw [he] at ha
        exact add_right_cancel (ha.trans (zero_add _).symm)
      rw [diag, diag]
    rw [E.compareCycles_apply hU _ _ _ hij]
    change E.equiv (hU i j hij) (cut F inf_le_left ((L i).denominator (x i)) -
      cut F inf_le_right ((L j).denominator (x j))) =
      cut G inf_le_left ((L i).numerator (x i)) - cut G inf_le_right ((L j).numerator (x j))
    rw [map_sub, (L i).agrees, (L j).agrees]
  let _ : FiniteDimensional K (ker D) :=
    Module.Finite.of_surjective (global F h).toLinearMap (global F h).surjective
  let _ : FiniteDimensional K (ker B) :=
    Module.Finite.of_surjective (global G h).toLinearMap (global G h).surjective
  have hc := compare D B (E.compareCycles hU) f g (Defect.pi fun i => (L i).poles)
    (Defect.pi fun i => (L i).zeros) ht
  rw [(global F h).finrank_eq, (global G h).finrank_eq]
  refine Eq.trans ?_ hc
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (L i).order.symm

end Identification

end WP.AlgebraicGeometry.MarkedCurves.SignedDegree
