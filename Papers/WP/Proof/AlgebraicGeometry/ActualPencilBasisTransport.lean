import Papers.WP.Proof.AlgebraicGeometry.ActualPencilGradedTransport

/-! A basis of the entire algebra compatible with any change of scalars. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open Table MvPolynomial

variable {m r : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    {S : Type} [CommRing S] [Algebra ℂ S]
    {p : Coord (weight m r) none →ₐ[ℂ] R}
    {q : Coord (weight m r) none →ₐ[ℂ] S}
    (f : R →+* S) (hf : ∀ i, f (p i) = q i)

attribute [local instance] standardGrading
namespace Transport
local notation "π₁" => Carrier.coordinates (universal_good (weight m r) none)
  (MvPolynomial.map p.toRingHom)
local notation "π₂" => Carrier.coordinates (universal_good (weight m r) none)
  (MvPolynomial.map q.toRingHom)

variable (p) in
def fullBasis : Module.Basis (Σ n, Monomial (weight m r) n) R (Fibre p) :=
  (DirectSum.Decomposition.isInternal (grade p)).collectedBasis (pieceBasis p)

variable (p) in
theorem fullBasis_apply (z : Σ n, Monomial (weight m r) n) :
    fullBasis p z = homogeneousTerm p z.2 1 := by
  classical
  unfold fullBasis
  rw [DirectSum.IsInternal.collectedBasis_coe]
  change ((pieceBasis p z.1 z.2).val) = _
  rw [pieceBasis, Module.Basis.map_apply]
  change (∑ w, homogeneousTerm p w (Pi.basisFun R _ z.2 w)) = _
  rw [Finset.sum_eq_single z.2]
  · rw [Pi.basisFun_apply, Pi.single_eq_same]
  · intro w _ hw
    rw [Pi.basisFun_apply, Pi.single_eq_of_ne hw]
    apply (π₁).injective
    funext i
    simp [homogeneousTerm]
  · simp

theorem change_basis (z : Σ n, Monomial (weight m r) n) :
    change f hf (fullBasis p z) = fullBasis q z := by
  rw [fullBasis_apply, change_term, map_one, fullBasis_apply]

end Transport


end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
