import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchReindex

/-! Recover an isomorphism of actual marked curves from a common position in the old family. -/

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

namespace Patch

variable {j : Index Y} {x : Model d}

def observes (F : Projection (stableSystem hr) Q P) (i : Index Z) (y : Model e) (p : Model d)
    (v : Point (P.family j).family.prestable.curve) : Prop :=
  ∃ (hy : y ∈ (Q i).coordinates.domain)
    (a : P.curve (F.onIndex i) (F.onChart i y) ⟶ P.curve j p),
      (F.fixed i hy a).point ≫ pullback.fst (P.family j).family.prestable.projection
        ((P j).coordinates.point p) = v

theorem identified {i l : Index Z} {y t : Model e} {p : Model d}
    {v : Point (P.family j).family.prestable.curve} (hs : Smooth (P.curve j p).prestable.projection)
    (h : observes (j := j) F i y p v) (h' : observes (j := j) F l t p v) :
    Nonempty (Q.curve i y ⟶ Q.curve l t) := by
  obtain ⟨hy,a,ha⟩ := h
  obtain ⟨ht,b,hb⟩ := h'
  have he : (F.fixed i hy a).point = (F.fixed l ht b).point :=
    pullback.hom_ext (ha.trans hb.symm)
      ((F.fixed i hy a).section_eq.trans (F.fixed l ht b).section_eq.symm)
  obtain ⟨u,_,_⟩ := (F.fixed_iff i l hy ht a b).mp he
  exact ⟨u⟩

variable (D : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]

local notation "S₀" => sheet D R hx he hY hZ
local notation "H₀" => familyPoint D R hx he hY hZ

include R hx he hY hZ in
theorem observes_near {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    ∀ᶠ w in 𝓝 (x,z), observes (j := j) F D.i ((S₀) w) w.1 ((H₀) w) := by
  obtain ⟨ha,hp⟩ := D.sheet_near R hx he hY hZ hz
  have ht := ha.continuousAt.tendsto
  rw [D.sheet_at R hx he hY hZ hz] at ht
  filter_upwards [ht.eventually (D.passage R hx hz),hp] with w h₁ h₂
  exact ⟨h₂.1,D.transported R hx h₂.1 h₁.1 h₁.2 h₂.2.2.1⟩
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
