import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFlatOrbits

/-! Flatness along fibres for metrics obtained from finite families of chart centres. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Projection

variable {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}
    (F : Projection H Q P) (R : P.Pairs) {B : Q.Pairs}
    {N : ℕ} (U : P.FiniteCover N)

open Pieces.Moving.FibreIntegral.Relative

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} (m : Fin N → Hermitian.Metric (line B l))
    {i : Index Z} {j : Index Y} {x : Model d} {z : ℂ} {a : ℂ → Model e}

local notation "W" r => mass R (FiniteCover.normalized R U r) j x

open LogCorrection

def FibreFlat (m₀ : Hermitian.Metric (line B l)) (i : Index Z) (y : Model e) : Prop :=
  ∀ (z : ℂ) (a : ℂ → Model e), AnalyticAt ℂ a z → a z = y →
    (∀ᶠ w in 𝓝 z, Nonempty (P.curve (F.onIndex i) (F.onChart i (a w)) ⟶
      P.curve (F.onIndex i) (F.onChart i y))) → LogFrame (Fibre.logMetric m₀ i ∘ a) z

theorem fibreMean_fibreFlat {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (h : ∀ r, F.baseWeight R U r i y ≠ 0 → FlatNear (m r) i y) :
    F.FibreFlat (F.fibreMean R U m) i y := by
  intro z a ha he hb
  subst y
  apply F.fibreMean_frame R U m (F.mapsChart i hy)
    ((ha.continuousAt.eventually ((Q i).coordinates.isOpen.eventually_mem hy)).and hb)
  intro r hr
  have ht := h r hr
  unfold FlatNear at ht
  exact ht.self_of_nhds z a ha rfl

theorem fibreMean_near {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (h : ∀ r, y ∈ tsupport (F.baseWeight R U r i) → FlatNear (m r) i y) :
    ∀ᶠ w in 𝓝 y, F.FibreFlat (F.fibreMean R U m) i w := by
  have hn : ∀ᶠ w in 𝓝 y, ∀ r, F.baseWeight R U r i w ≠ 0 → FlatNear (m r) i w := by
    apply eventually_all.mpr
    intro r
    by_cases hr : y ∈ tsupport (F.baseWeight R U r i)
    · exact ((h r hr).open_near (m r)).mono fun _ hw _ => hw
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hr] with w hw hne
    exact (hne hw).elim
  filter_upwards [hn,(Q i).coordinates.isOpen.eventually_mem hy] with w hw hi
  exact F.fibreMean_fibreFlat R U m hi hw

theorem metric_at_sites (m₀ : Hermitian.Metric (line B l))
    (V : Fin N → Finset (Site Q)) :
    ∃ (M : Hermitian.Metric (line B l)) (O : Fin N → Index Z → Set (Model e)),
      (∀ r i, IsOpen (O r i)) ∧
      (∀ r t, t ∈ V r → t.coord ∈ O r t.chart) ∧
      (∀ r i j y v, y ∈ (Q i).coordinates.domain → v ∈ O r j →
        Nonempty (Q.curve i y ⟶ Q.curve j v) → y ∈ O r i) ∧
      ∀ i y, y ∈ (Q i).coordinates.domain →
        (∀ r, y ∈ tsupport (F.baseWeight R U r i) → y ∈ O r i) →
        ∀ᶠ w in 𝓝 y, F.FibreFlat M i w := by
  choose m' hm using fun r => flat_sites m₀ (V r)
  let O (r : Fin N) (i : Index Z) :=
    {y | y ∈ (Q i).coordinates.domain ∧ FlatNear (m' r) i y}
  refine ⟨F.fibreMean R U m',O,?_,fun r t ht => ⟨t.inside,hm r t ht⟩,?_,?_⟩
  · intro r i
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact ((Q i).coordinates.isOpen.eventually_mem hy.1).and (hy.2.open_near (m' r))
  · intro r i j y v hy hv he
    exact ⟨hy,hv.2.along (m' r) hy hv.1 he.some⟩
  intro i y hy h
  exact F.fibreMean_near R U m' hy (fun r hr => (h r hr).2)

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
