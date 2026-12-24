import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechNormalizedTransition

/-! The complete coefficient comparison from two scalar extensions and a middle isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A U V : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

local notation "K" => S ⊗[R] S
local notation "K₂" => RightOverlapScalarRing R S
local notation "X" => K ⊗[S] A
local notation "Y" => K₂ ⊗[S] A

/-- Compute the pair arrow and all its scalar and degree laws before evaluating it on frames.
The two original scalar actions on the tensor product are kept distinct. -/
structure ActualFramedPairComparison [CommRing U] [CommRing V]
    [Algebra K U] [Algebra K V] [Algebra K₂ V]
    (G : ℕ → Submodule S A)
    (l : X ≃ₐ[K] U) (m : U ≃ₐ[K] V) (r : Y ≃ₐ[K₂] V) where
  map : X ≃ₐ[R] Y
  commutes (t : K) :
    map (algebraMap K X t) = algebraMap K₂ Y (show K₂ from t)
  square (x : X) : m (l x) = r (map x)
  grade (d : ℕ) (x : X) : map x ∈ (G d).baseChange K₂ ↔ x ∈ (G d).baseChange K

/-- Transport the actual comparison across the two frame changes. The homogeneous
submodules on the intermediate section rings are read only by their membership tests. -/
def actualFramedPairComparison
    [CommRing U] [CommRing V] [Algebra K U] [Algebra K V] [Algebra K₂ V]
    (G : ℕ → Submodule S A)
    (l : X ≃ₐ[K] U) (m : U ≃ₐ[K] V) (r : Y ≃ₐ[K₂] V)
    (hV : ∀ k : K, algebraMap K V k = algebraMap K₂ V (show K₂ from k))
    (P : ℕ → U → Prop) (Q : ℕ → V → Prop)
    (hl : ∀ d x, P d (l x) ↔ x ∈ (G d).baseChange K)
    (hm : ∀ d x, Q d (m x) ↔ P d x)
    (hr : ∀ d x, Q d (r x) ↔ x ∈ (G d).baseChange K₂) :
    ActualFramedPairComparison G l m r := by
  let e := l.toRingEquiv.trans (m.toRingEquiv.trans r.toRingEquiv.symm)
  have hs (x : X) : m (l x) = r (e x) := (r.apply_symm_apply _).symm
  have hc (x : K) : e (algebraMap K X x) = algebraMap K₂ Y (show K₂ from x) := by
    apply r.injective
    rw [← hs, l.commutes, m.commutes, hV, r.commutes]
  let i : X ≃ₐ[R] Y := {
    __ := e
    commutes' := fun x => by
      change e (algebraMap R X x) = algebraMap R Y x
      rw [IsScalarTower.algebraMap_apply R K X, IsScalarTower.algebraMap_apply R K₂ Y]
      exact hc (algebraMap R K x) }
  refine ⟨i, hc, hs, ?_⟩
  intro d x
  exact (hr d (e x)).symm.trans
    ((iff_of_eq (congrArg (Q d) (hs x).symm)).trans ((hm d (l x)).trans (hl d x)))

end WP.AlgebraicGeometry.AffineDescent.AffineCech
