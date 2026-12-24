import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneExcision

/-! The orbit support of an excision is compact and every representative is regular. -/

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
    [∀ t, LocallyOfFiniteType (Z t).ground] {S : Q.Pairs} (m : Hermitian.Metric (line S 0))

namespace Excision

variable {F : Projection (stableSystem hr) Q P} {m : Hermitian.Metric (line S 0)}
    (E : Excision F m)

def support : Set Q.Orbits :=
  closure {v | ∃ (i : Index Z) (y : Model e) (hy : y ∈ (Q i).coordinates.domain),
    Q.orbit ⟨i, y, hy⟩ = v ∧ E.weight i y ≠ 0}

theorem support_compact [CompactSpace Q.Orbits] : IsCompact E.support :=
  isClosed_closure.isCompact

variable (i : Index Z) {y : Model e} (hy : y ∈ (Q i).coordinates.domain)

theorem orbit_support (h : y ∈ tsupport (E.weight i)) :
    Q.orbit ⟨i, y, hy⟩ ∈ E.support := by
  by_contra hn
  have hc : IsClosed E.support := isClosed_closure
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) h
  filter_upwards [orbit_eventually hc.isOpen_compl hy hn] with w hw
  obtain ⟨hw,hh⟩ := hw
  exact not_not.mp fun hne => hh (subset_closure ⟨i,w,hw,rfl,hne⟩)

theorem support_iff :
    Q.orbit ⟨i, y, hy⟩ ∈ E.support ↔ y ∈ tsupport (E.weight i) := by
  refine ⟨?_,E.orbit_support i hy⟩
  intro hv
  by_contra hn
  have he : ∀ᶠ w in 𝓝 y, E.weight i w = 0 := notMem_tsupport_iff_eventuallyEq.mp hn
  obtain ⟨v,⟨a,t,ht,ha,hne⟩,w,hw,hw',h⟩ :=
    ((mem_closure_iff_frequently.mp hv).and_eventually
      (Projection.orbit_window i S hy he)).exists
  obtain ⟨f⟩ := (Q.orbit_eq ⟨a,t,ht⟩ ⟨i,w,hw'⟩).mp (ha.trans h.symm)
  exact hne ((E.invariant a i t w ht hw' f).trans hw)

theorem support_regular (h : Q.orbit ⟨i, y, hy⟩ ∈ E.support) :
    F.regularPoint i y hy :=
  E.regular i y hy ((E.support_iff i hy).mp h)

end Excision

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
