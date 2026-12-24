import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.Topology.ContinuousMap.Basic

/-! A conductor diagram has the actual topological pushout when its
finite projection is injective away from the original conductor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 950000 in
-- Descend the actual map along the closed surjective projection and use its actual conductor fibres.
/-- A Cartesian conductor square with a closed surjective projection
which is injective off the original conductor is a pushout on the
actual underlying topological spaces. -/
theorem actualFiniteConductor_topologicalIsPushout
    {W N D X : Scheme.{0}} (a : W ⟶ N) (b : W ⟶ D) (f : N ⟶ X) (g : D ⟶ X)
    [Surjective f] [UniversallyClosed f] (H : IsPullback a b f g)
    (hInjective : Set.InjOn f (f ⁻¹' (Set.range g)ᶜ)) :
    IsPushout a.base b.base f.base g.base := by
  let hQuot : IsQuotientMap f := f.isClosedMap.isQuotientMap f.continuous f.surjective
  have hCross (Q : PushoutCocone a.base b.base) (x : N) (y : D) (h : f x = g y) :
      Q.inl x = Q.inr y := by
    obtain ⟨w, ha, hb⟩ := Scheme.exists_preimage_of_isPullback H x y h
    have hQ := congrArg (fun m : W.carrier ⟶ Q.pt ↦ m w) Q.condition
    change Q.inl (a.base w) = Q.inr (b.base w) at hQ
    rwa [ha, hb] at hQ
  have hThrough (Q : PushoutCocone a.base b.base) : Function.FactorsThrough Q.inl f := by
    intro x y hxy
    by_cases hD : f x ∈ Set.range g
    · obtain ⟨z, hz⟩ := hD
      exact (hCross Q x z hz.symm).trans (hCross Q y z (hxy.symm.trans hz.symm)).symm
    · have hy : y ∈ f ⁻¹' (Set.range g)ᶜ := by
        change f y ∉ Set.range g
        rwa [← hxy]
      exact congrArg Q.inl (hInjective hD hy hxy)
  let desc (Q : PushoutCocone a.base b.base) : X.carrier ⟶ Q.pt :=
    TopCat.ofHom (hQuot.lift (f := f.base.hom) Q.inl.hom (hThrough Q))
  have hf (Q : PushoutCocone a.base b.base) (x : N) : desc Q (f x) = Q.inl x :=
    congrArg (fun m : C(N, Q.pt) ↦ m x) (hQuot.lift_comp Q.inl.hom (hThrough Q))
  have hg (Q : PushoutCocone a.base b.base) (y : D) : desc Q (g y) = Q.inr y := by
    obtain ⟨x, hx⟩ := f.surjective (g y)
    rw [← hx, hf]
    exact hCross Q x y hx
  refine IsPushout.of_isColimit'
    ⟨congrArg (fun m : W ⟶ X ↦ m.base) H.w⟩
    (PushoutCocone.IsColimit.mk _ desc ?_ ?_ ?_)
  · intro Q
    ext x
    exact hf Q x
  · intro Q
    ext y
    exact hg Q y
  · intro Q m hm _
    ext x
    obtain ⟨y, rfl⟩ := f.surjective x
    exact (congrArg (fun k : N.carrier ⟶ Q.pt ↦ k y) hm).trans (hf Q y).symm

end WP.AlgebraicGeometry.MarkedCurves
