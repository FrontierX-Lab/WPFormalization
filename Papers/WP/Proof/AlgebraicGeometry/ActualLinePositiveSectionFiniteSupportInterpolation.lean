import Papers.WP.Proof.AlgebraicGeometry.ActualAffineFiniteClosedPointInterpolation
import Papers.WP.Proof.AlgebraicGeometry.ActualLinePowerBasicOpenLift

/-! Prescribing vanishing and nonvanishing at finitely many original
closed points via a genuine affine positive section chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1450000 in
-- Use evaluation at the actual original maximal ideals in the actual affine chart.
/-- On an original affine nonvanishing open, any simultaneous pattern
of zeros at finitely many original closed points lifts to a genuine
positive power section of the same line. Its original nonvanishing
is a basic open of that same affine chart. -/
theorem exists_actualLinePowerSection_finitePoint_nonvanishingPattern
    {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    {ι : Type} [Finite ι] (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    (hAffine : ∀ i, IsAffineOpen ((⊤ : X.Opens) ⊓ O i))
    (hOverlap : ∀ i j, IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)))
    (hu : ∀ i j, IsUnit (u i j))
    {d : ℕ} (hd : 0 < d) (s : actualZariskiLinePowerSections O u d)
    (hW : IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O u s))
    {J : Type} [Finite J] (p : J → X) (hp : Function.Injective p)
    (hClosed : ∀ j, IsClosed ({p j} : Set X)) (w : J → K)
    (hPlaced : ∀ j, w j ≠ 0 → p j ∈ actualZariskiLinePowerSections_nonvanishing O u s) :
    ∃ (e : ℕ) (_ : 0 < e) (t : actualZariskiLinePowerSections O u e),
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O u t) ∧
        (∀ j, p j ∈ actualZariskiLinePowerSections_nonvanishing O u t ↔ w j ≠ 0) := by
  let W := actualZariskiLinePowerSections_nonvanishing O u s
  let J₀ := {j : J // p j ∈ W}
  let x (j : J₀) : W.toScheme := ⟨p j, j.property⟩
  have hx : Function.Injective x := by
    intro a b h
    exact Subtype.ext (hp (congrArg Subtype.val h))
  obtain ⟨r, ε, hε, hr⟩ := exists_actualAffineClosedPointEvaluation_interpolation
    q hW x hx (fun j => hClosed j) (fun j => w j)
  obtain ⟨n, _, hn, t, ht, _⟩ :=
    exists_actualLinePowerSection_basicOpen O u s hAffine hOverlap hu hd r
  refine ⟨n * d, hn, t, ?_, ?_⟩
  · rw [ht]
    exact hW.basicOpen r
  · intro j
    rw [ht]
    by_cases hj : p j ∈ W
    · let j₀ : J₀ := ⟨j, hj⟩
      let z := hW.isoSpec.hom (x j₀)
      have hz : hW.fromSpec z = p j :=
        congrArg (fun f : W.toScheme ⟶ X => f (x j₀)) hW.isoSpec_hom_fromSpec
      rw [← hz, ← Scheme.Hom.mem_preimage, hW.fromSpec_preimage_basicOpen]
      change r ∉ z.asIdeal ↔ w j ≠ 0
      rw [← hε j₀, RingHom.mem_ker]
      change ε j₀ r ≠ 0 ↔ w j ≠ 0
      rw [hr j₀]
    · exact iff_of_false (fun h => hj (X.basicOpen_le r h)) (fun h => hj (hPlaced j h))

end WP.AlgebraicGeometry.MarkedCurves
