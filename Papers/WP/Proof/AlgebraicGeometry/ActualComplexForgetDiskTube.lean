import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchNeighborhood

/-! The moving disk system tests every point of every sufficiently near fibre. -/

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

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}

namespace System

variable {j : Index Y} {x : Model d} (S : System F (P.curve j x))
    (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)


variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
  [Smooth (P.curve j x).prestable.projection]


include R hx he hY hZ

variable [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "U" i => Patch.familyPoint (S.patch i) R hx he hY hZ
local notation "D" i => Patch.disk (S.patch i)

theorem family_tube (G : Model d → Point (P.family j).family.prestable.curve → Prop)
    (h : ∀ i, ∀ z ∈ ball (0 : ℂ) ((D i).r / 4), ∀ᶠ w in 𝓝 (x, z), G w.1 ((U i) w)) :
    ∀ᶠ y in 𝓝 x, ∀ t : Rational ((P.family j).family.prestable.projection ≫ (P.family j).ground),
      t.val ≫ (P.family j).family.prestable.projection = (P j).coordinates.point y →
      G y t.val := by
  let _ : ∀ i, LocallyOfFiniteType (Y i).ground := fun i => by
    have : Smooth (Y i).ground := SmoothOfRelativeDimension.smooth d _
    infer_instance
  let _ := (P.family j).family.prestable.proper
  have ha : PointLimit (P j).coordinates.point (𝓝 x) ((P j).coordinates.point x) :=
    fun r => (((P j).coordinates.analytic x hx).self_of_nhds r).continuousAt
  apply Ultra.tube (P.family j).family.prestable.projection (P.family j).ground
    (P j).coordinates.point ha G
  intro t ht
  let q : Rational (P.curve j x).prestable.projection :=
    ⟨pullback.lift t.val (𝟙 _) (ht.trans (Category.id_comp _).symm),pullback.lift_snd _ _ _⟩
  obtain ⟨i,z,hz,heq⟩ := S.covers q
  have hc : z ∈ closedBall (0 : ℂ) (D i).r :=
    ball_subset_closedBall (ball_subset_ball (by have := (D i).pos; linarith) hz)
  have hb : (U i) (x, z) = t.val := by
    rw [(S.patch i).family_at R hx he hY hZ hc,heq]
    exact pullback.lift_fst _ _ _
  rw [← hb]
  exact (S.patch i).disk_neighborhood R hx he hY hZ hc G (h i z hz)

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
