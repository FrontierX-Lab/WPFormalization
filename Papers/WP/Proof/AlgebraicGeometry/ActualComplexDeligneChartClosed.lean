import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSubordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSafeTube

/-! A closed chartwise representative for each closed set of orbits. -/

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


namespace Passage

open Deligne Deligne.Symbol Moving Moving.FibreIntegral.Relative
variable (F : Projection (stableSystem hr) Q P) (R : P.Pairs)
    {j : Index Y} {x : Model d} {x₀ : Model d} {k₀ : DetFrames P} {W : NormalWindow k₀ j}
    {B : Type} [CommRing B] {D : Symbol.Germ B (k₀ j) (P j).coordinates x₀}

def chartClosed (K : Set Q.Orbits) (l : Index Z) : Set (Model e) :=
  closure {y | ∃ h : y ∈ (Q l).coordinates.domain, Q.orbit ⟨l, y, h⟩ ∈ K}

theorem chartClosed_iff {K : Set Q.Orbits} (hk : IsClosed K)
    {l : Index Z} {y : Model e} (h : y ∈ (Q l).coordinates.domain) :
    y ∈ chartClosed K l ↔ Q.orbit ⟨l, y, h⟩ ∈ K := by
  refine ⟨?_,fun a => subset_closure ⟨h,a⟩⟩
  intro hy
  by_contra hn
  obtain ⟨w,⟨hw,h₁⟩,⟨_,h₂⟩⟩ :=
    ((mem_closure_iff_frequently.mp hy).and_eventually
      (orbit_eventually hk.isOpen_compl h hn)).exists
  exact h₂ h₁

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
