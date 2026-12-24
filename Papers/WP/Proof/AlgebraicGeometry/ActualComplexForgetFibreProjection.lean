import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreTransport

/-! Every fibre point is reached on each chosen projection atlas. -/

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

namespace Projection

open Fibre Tail

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P)
    {C : StableMarkedCurveFamily k g n}

def fixed (i : Index Z) {x : Model e} (hx : x ∈ (Q i).coordinates.domain)
    (u : P.curve (F.onIndex i) (F.onChart i x) ⟶ C) : Lift hr C :=
  ⟨Q.family i,(Q i).affine,reduced_piece Q i,(Q i).coordinates.point x,
    (Q i).coordinates.ground_eq hx,F.contracted i hx ≫ u⟩

theorem fixed_exists (hZ : chartAtlas Z) [Smooth C.prestable.projection]
    (a : k ⟶ C.prestable.curve) (ha : a ≫ C.prestable.projection = 𝟙 _) :
    ∃ (i : Index Z) (x : Model e) (hx : x ∈ (Q i).coordinates.domain)
      (u : P.curve (F.onIndex i) (F.onChart i x) ⟶ C), (F.fixed i hx u).point = a := by
  obtain ⟨B,rfl⟩ := exists_lift hr C a ha
  obtain ⟨i,x,hx,⟨b⟩⟩ := Q.covers hZ B.source
  let _ := reduced_piece Q i
  obtain ⟨t,ht⟩ := B.reindex (Q.family i) ((Q i).coordinates.point x)
    ((Q i).coordinates.ground_eq hx) b.symm
  let u : P.curve (F.onIndex i) (F.onChart i x) ⟶ C := (F.contracted i hx).symm ≫ t
  refine ⟨i,x,hx,u,?_⟩
  have he : F.contracted i hx ≫ u = t := by
    change _ ≫ Groupoid.inv _ ≫ _ = _
    simp
  unfold fixed
  rw [he]
  exact ht

theorem fixed_iff [Smooth C.prestable.projection] (i j : Index Z)
    {x y : Model e} (hx : x ∈ (Q i).coordinates.domain) (hy : y ∈ (Q j).coordinates.domain)
    (u : P.curve (F.onIndex i) (F.onChart i x) ⟶ C)
    (v : P.curve (F.onIndex j) (F.onChart j y) ⟶ C) :
    (F.fixed i hx u).point = (F.fixed j hy v).point ↔
      ∃! a : Q.curve i x ⟶ Q.curve j y,
        a.iso.hom ≫ (F.fixed j hy v).contract = (F.fixed i hx u).contract :=
  (F.fixed i hx u).point_iff (F.fixed j hy v)

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
