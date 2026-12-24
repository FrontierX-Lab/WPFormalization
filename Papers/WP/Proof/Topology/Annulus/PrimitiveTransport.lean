import Papers.WP.Proof.Topology.Annulus.SimpleEssentialPrimitive

noncomputable section
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Topology.SimpleLoopPrimitive

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def homeomorphMap (e : X ≃ₜ Y) : C(X,Y) := ⟨e,e.continuous⟩

lemma mapLoop_homeomorph_simple (e : X ≃ₜ Y) (f : ClosedLoop X) (hf : f.Simple) :
    (mapLoop (homeomorphMap e) f).Simple := by
  intro s hs t ht he
  exact hf hs ht (e.injective he)

lemma mapLoop_homeomorph_inverse (e : X ≃ₜ Y) (f : ClosedLoop X) :
    mapLoop (homeomorphMap e.symm) (mapLoop (homeomorphMap e) f) = f := by
  apply mapLoop_eq_of_pointwise
  intro t
  exact e.symm_apply_apply (f.map t)

lemma mapLoop_homeomorph_essential (e : X ≃ₜ Y) (f : ClosedLoop X)
    (hf : basedClass f ≠ 1) : basedClass (mapLoop (homeomorphMap e) f) ≠ 1 := by
  intro he
  have hnull : basedClass (mapLoop (homeomorphMap e.symm) (mapLoop (homeomorphMap e) f)) = 1 := by
    rw [← basedClass_map,he,map_one]
    rfl
  exact hf (mapLoop_homeomorph_inverse e f ▸ hnull)

/-- Transfer to any actual space equipped with an actual homeomorphism to the
punctured plane, such as the constructed cyclic hyperbolic annular quotient. -/
theorem simple_essential_primitive_of_homeomorph (e : X ≃ₜ {z : ℂ // z ≠ 0})
    (f : ClosedLoop X) (hsimple : f.Simple) (hessential : basedClass f ≠ 1) :
    ∀ d : FundamentalGroup X (f.map 0), ∀ m : ℕ, 2 ≤ m → d^m ≠ basedClass f := by
  apply primitive_of_map (homeomorphMap e) f
  exact simple_essential_primitive _ (mapLoop_homeomorph_simple e f hsimple)
    (mapLoop_homeomorph_essential e f hessential)

end WP.Topology.SimpleLoopPrimitive
