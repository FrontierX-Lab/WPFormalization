import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneExcision

/-! Retain both open sets and their uniform safety property during nodal excision. -/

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
    (j : Index Y) {x : Model d} {x₀ : Model d} {k₀ : DetFrames P} {W : NormalWindow k₀ j}
    {B : Type} [CommRing B] {D : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    [∀ t, LocallyOfFiniteType (Z t).ground] {S : Q.Pairs} (m : Hermitian.Metric (line S 0))

include R in
theorem excise_strong [CompactSpace Q.Orbits]
    (hf : ∀ l y (hy : y ∈ (Q l).coordinates.domain),
      Q.orbit ⟨l, y, hy⟩ ∈ F.nodeLocus → ∀ᶠ w in 𝓝 y, F.FibreFlat m l w)
    (hx : x ∈ (P j).coordinates.domain) (hW : Evaluation.Realizes D W) (hw : x ∈ W.domain) :
    ∃ E : Excision F m, ∃ U V₁ : Set Q.Orbits,
      IsOpen U ∧ IsOpen V₁ ∧ F.nodeLocus ⊆ U ∧ closure U ⊆ V₁ ∧
      (∀ i y (hy : y ∈ (Q i).coordinates.domain),
        y ∈ E.K i ↔ Q.orbit ⟨i, y, hy⟩ ∈ closure U) ∧
      (∀ᶠ z in 𝓝 x, ∀ v ∈ V₁, SafeAt F j m W v z) ∧
      (∀ᶠ z in 𝓝 x, ∀ hz : z ∈ W.domain, E.Clears hz) := by
  obtain ⟨U,V,hu,hv,hn,hc,h⟩ := safe_tube F R j m hf hx hW hw
  obtain ⟨ρ,hs,hi,ho,ht⟩ := trim S F.closed_nodeLocus hu hn
  let K (i : Index Z) := chartClosed (closure U) i ∪ (Q i).coordinates.domainᶜ
  have hk (i : Index Z) (y : Model e) (hy : y ∈ (Q i).coordinates.domain) :
      y ∈ K i ↔ Q.orbit ⟨i, y, hy⟩ ∈ closure U := by
    change (_ ∨ y ∉ (Q i).coordinates.domain) ↔ _
    rw [or_iff_left (not_not.mpr hy),chartClosed_iff isClosed_closure hy]
  have h₁ : ∀ i y, y ∈ (Q i).coordinates.domain → y ∈ K i →
      ∀ᶠ w in 𝓝 y, F.FibreFlat m i w := by
    intro i y hy hK
    filter_upwards [orbit_eventually hv hy (hc ((hk i y hy).mp hK))] with w hw'
    obtain ⟨hw'',ht'⟩ := hw'
    exact (h.self_of_nhds _ ht' i w hw'' rfl).1
  have h₂ : ∀ i y, y ∉ K i → ρ i y = 1 := by
    intro i y hy
    have hw' : y ∈ (Q i).coordinates.domain := not_not.mp fun a => hy (Or.inr a)
    exact ho i y hw' fun a => hy ((hk i y hw').mpr (subset_closure a))
  have h₃ : ∀ i y (hy : y ∈ (Q i).coordinates.domain),
      y ∈ tsupport (ρ i) → F.regularPoint i y hy := by
    intro i y hy hT
    by_contra h₀
    exact (notMem_tsupport_iff_eventuallyEq.mpr (ht i y hy ((F.mem_nodeLocus i hy).mpr h₀))) hT
  refine ⟨⟨K,fun i => isClosed_closure.union (Q i).coordinates.isOpen.isClosed_compl,
    h₁,ρ,hs,hi,h₂,h₃⟩,U,V,hu,hv,hn,hc,hk,h,?_⟩
  filter_upwards [h] with z hz hz' T ha hb
  have h₀ := mem_closedBall_self (x := (0 : ℂ)) T.disk.pos.le
  have hs' := (hz _ (hc ((hk T.i _ (T.lands 0)).mp hb)) T.i _ (T.lands 0) rfl).2
  rw [← T.position 0 h₀] at ha
  exact hs' hz' _ ha

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
