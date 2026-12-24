import Papers.WP.Proof.AlgebraicGeometry.ActualPencilProperFlat

/-! The ring homomorphism for change of the coefficient scheme. -/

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

def change : Fibre p →+* Fibre q :=
  let h := universal_good (weight m r) none
  let u := MvPolynomial.map (σ := Bool) p.toRingHom
  let v := MvPolynomial.map (σ := Bool) q.toRingHom
  let w := MvPolynomial.map (σ := Bool) f
  let e := Carrier.specialize h (w.comp u) h v (fun i j k => by
    dsimp only [w, u, v, RingHom.comp_apply]
    rw [map_map, show f.comp p.toRingHom = q.toRingHom from RingHom.ext hf])
  e.toRingEquiv.toRingHom.comp (Carrier.changeScalars h u w)

theorem coord_change (x : Fibre p) (i : Primitive m r) :
    π₂ (change f hf x) i = MvPolynomial.map f (π₁ x i) := rfl

theorem change_ground (x : R) :
    change f hf (algebraMap R (Fibre p) x) = algebraMap S (Fibre q) (f x) := by
  apply (π₂).injective
  funext i
  rw [coord_change]
  change MvPolynomial.map f (π₁ (algebraMap (MvPolynomial Bool R) (Fibre p) (C x)) i) =
    π₂ (algebraMap (MvPolynomial Bool S) (Fibre q) (C (f x))) i
  rw [Carrier.coord_scalar, Carrier.coord_scalar]
  dsimp only
  split <;> simp

theorem change_term {n : ℕ} (z : Monomial (weight m r) n) (x : R) :
    change f hf (homogeneousTerm p z x) = homogeneousTerm q z (f x) := by
  apply (π₂).injective
  funext i
  rw [coord_change]
  simp only [homogeneousTerm, LinearEquiv.apply_symm_apply]
  split <;> simp

theorem change_grade {n : ℕ} (x : Fibre p) (hx : x ∈ grade p n) :
    change f hf x ∈ grade q n := by
  obtain ⟨c, rfl⟩ := (piece_iff_mem p).mpr hx
  rw [map_sum]
  exact Submodule.sum_mem _ fun z _ => by rw [change_term]; exact term_mem q z _

end Transport


end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
