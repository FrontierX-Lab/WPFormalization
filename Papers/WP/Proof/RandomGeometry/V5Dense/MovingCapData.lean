import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapPhysicalMoments

/-! Physical planar waists in a moving band, with the original labelled sides. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.DenseCapCount
open WP WP.External
universe u v w

/-- Eligible cusp sizes, indexed by the size minus two. -/
def movingCapBand (K : ℕ → ℝ) (g : ℕ) : Finset ℕ :=
  let k₀ := ⌊K g⌋₊
  (Finset.range (2*k₀+1)).filter (fun j => k₀ ≤ j+2 ∧ j+2 ≤ 2*k₀)

variable (K L : ℕ → ℝ) {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {g n : ℕ}

open Classical in
/-- All primitive waists with the given type and length cutoff. -/
def movingCaps (X : G.Moduli g n (fun _ => 0)) : Finset (H.Primitive g n X) :=
  (movingCapBand K g).biUnion fun j => H.shortPlanar X (j+2) (L g)

open Classical in
/-- Strictly nested ordered pairs, with the outer waist first. -/
def movingNestedPairs (X : G.Moduli g n (fun _ => 0)) :
    Finset (H.Primitive g n X × H.Primitive g n X) :=
  ((movingCaps K L (H := H) X) ×ˢ (movingCaps K L (H := H) X)).filter fun q =>
    ∃ S₀ S₁ : Finset (Fin n),
      H.planarSide q.1 = some S₀ ∧ H.planarSide q.2 = some S₁ ∧ S₁ ⊂ S₀

end WP.V5.DenseCapCount
