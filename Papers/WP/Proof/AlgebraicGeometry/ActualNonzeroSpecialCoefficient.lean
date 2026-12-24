import Papers.WP.Proof.AlgebraicGeometry.ActualStableGaussCentre
import Papers.WP.Proof.AlgebraicGeometry.ActualStableIntegralMatrixExtension

/-! An actual nonzero special coefficient is a unit at some special component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R))

local notation "r" => Spec.algebraMap R (ResidueField R)

theorem exists_special_generic_of_residue_nonzero [GeometricallyReduced q]
    {U : X.Opens} (s : Γ(X,U)) (hs : (pullback.fst q r).app U s ≠ 0) :
    ∃ x : genericPoints ↥(q.fiber (closedPoint R)),
      q.fiberι (closedPoint R) x.val ∈ X.basicOpen s := by
  let j := pullback.fst q r
  let _ : IsReduced (pullback q r) :=
    GeometricallyReduced.geometrically_isReduced r _ _ (IsPullback.of_hasPullback q r)
  have he : (j ⁻¹ᵁ X.basicOpen s : Set ↥(pullback q r)).Nonempty := by
    rw [j.preimage_basicOpen]
    exact (Opens.ne_bot_iff_nonempty _).mp (hs ∘ (basicOpen_eq_bot_iff _).mp)
  obtain ⟨y, hy⟩ := he
  have hz : j y ∈ Set.range (q.fiberι (closedPoint R)) := by
    rw [q.range_fiberι]
    change (pullback.fst q r ≫ q) y = closedPoint R
    rw [pullback.condition]
    exact IsLocalRing.PrimeSpectrum.comap_residue R (pullback.snd q r y)
  obtain ⟨z, h⟩ := hz
  let P := q.fiberι (closedPoint R) ⁻¹ᵁ X.basicOpen s
  have hn : (P : Set ↥(q.fiber (closedPoint R))).Nonempty := by
    refine ⟨z, ?_⟩
    change q.fiberι (closedPoint R) z ∈ X.basicOpen s
    rw [h]
    exact hy
  have hd : Dense (genericPoints ↥(q.fiber (closedPoint R))) :=
    dense_iff_closure_eq.mpr genericPoints.closure
  obtain ⟨x, hx, hg⟩ := hd.inter_open_nonempty _ P.isOpen hn
  exact ⟨⟨x,hg⟩, hx⟩

end WP.AlgebraicGeometry.MarkedCurves
