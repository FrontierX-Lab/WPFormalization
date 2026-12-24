import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetArcCollision

/-! Lift a formal direction through a collision on a specified chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Arc

open PencilSlice

variable {P : Pieces Y d} {Q : Pieces Z e}

theorem resolve (hr : 2 < 2 * g + n) (F : Projection (stableSystem hr) Q P)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    (t : Fin n) (h : Projection.collides (stableSystem hr) Q i t z)
    (p : A ⟶ (P.family (F.onIndex i)).base)
    (hp : o ≫ p = (P (F.onIndex i)).coordinates.point (F.onChart i z)) :
    ∃ G : Family g (n + 1), IsAffine G.base ∧ IsReduced G.base ∧
      ∃ v : A ⟶ G.base, v ≫ G.ground = pi ∧
        Nonempty (cartesianStableFamily G.family (o ≫ v) ⟶ Q.curve i z) ∧
        ∀ [IsAffine G.base] [IsReduced G.base],
          Nonempty (cartesianStableFamily (drop hr G).old v ⟶
            cartesianStableFamily (P.family (F.onIndex i)).family p) := by
  let C := P.curve (F.onIndex i) (F.onChart i z)
  let B := F.fixed i hz (𝟙 C)
  have hm : B.point = C.prestable.marks t := (B.point_eq_iff t).mpr h
  obtain ⟨G,hg,hr',v,U,hu,hb,⟨a⟩,ha⟩ := insert hr (P.family (F.onIndex i)).family t _ p hp
  obtain ⟨b,_,_⟩ := U.collision_unique (B' := B) t hu hm
  exact ⟨G,hg,hr',v,hb,⟨a.symm ≫ b⟩,ha⟩

theorem source (hr : 2 < 2 * g + n) (F : Projection (stableSystem hr) Q P)
    (hZ : chartAtlas Z) (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    (t : Fin n) (h : Projection.collides (stableSystem hr) Q i t z)
    (p : A ⟶ (P.family (F.onIndex i)).base)
    (hp : o ≫ p = (P (F.onIndex i)).coordinates.point (F.onChart i z)) :
    ∃ y : Jet.D ⟶ (Q.family i).base,
      Jet.red ≫ y = (Q i).coordinates.point z ∧ y ≫ (Q.family i).ground = Jet.base ∧
      Nonempty (cartesianStableFamily (old (stableSystem hr) Q i).family y ⟶
        cartesianStableFamily (P.family (F.onIndex i)).family (step ≫ p)) := by
  let _ := reduced_piece Q i
  obtain ⟨G,_,_,v,hb,⟨a⟩,hG⟩ := resolve hr F i hz t h p hp
  have he : (o ≫ v) ≫ G.ground = 𝟙 _ := by rw [Category.assoc,hb,opi]
  obtain ⟨W,L,w,_,_,hw,hw'⟩ := Jet.compare (A := G) hr Q hZ i hz _ he a
  obtain ⟨b,h₁,h₂⟩ := lift L.left v w hw.symm
  obtain ⟨_,⟨e⟩⟩ := Jet.onSpan (A := G) (B := Q.family i) hr L (step ≫ b) t
  rw [Category.assoc,h₂] at e
  refine ⟨(step ≫ b) ≫ L.right,?_,?_,?_⟩
  · rw [← Category.assoc,← Category.assoc,red,h₁,hw']
  · rw [Category.assoc,← L.comm,← Category.assoc,Category.assoc step,h₂,Category.assoc,hb,base]
  let f : cartesianStableFamily (drop hr G).old v ⟶
      cartesianStableFamily (P.family (F.onIndex i)).family p := hG.some
  exact ⟨e.symm ≫ (cartesianStableFamilyComposition v step).inv.app _ ≫
    (cartesianStableFamilyFunctor step).map f ≫ (cartesianStableFamilyComposition p step).hom.app _⟩

end Arc

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
