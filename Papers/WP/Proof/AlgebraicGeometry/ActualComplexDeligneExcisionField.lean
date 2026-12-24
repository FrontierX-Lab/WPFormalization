import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWideExcision

/-! Realize the invariant excision weight on the family of disks. -/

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

open Moving.FibreIntegral

variable {a : Index Y} {x : Model d} (S : System F (P.curve a x))
    (R : P.Pairs) (hx : x ∈ (P a).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve a x).prestable.projection]
    [∀ i, SmoothOfRelativeDimension d (Y i).ground]



open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ

local notation "I" i => Patch.i (S.patch i)
local notation "K" i => closedBall (0 : ℂ) (Disk.r (S.disk i))


open Relative.Density

theorem excision_field [∀ t, LocallyOfFiniteType (Z t).ground] {V : Q.Pairs}
    {m : Hermitian.Metric (line V 0)} (E : Passage.Excision F m) :
    ∃ s : Relative.Field (U), ∀ i z, z ∈ (K i) →
      s.val i =ᶠ[𝓝 (x,z)] E.weight (I i) ∘ (L i) := by
  apply S.field_of_invariant R hx he hY hZ E.weight
  · intro i z hz
    obtain ⟨ha,hl⟩ := (S.patch i).sheet_near R hx he hY hZ hz
    filter_upwards [ha.eventually_analyticAt,hl] with p hp ht
    exact ((E.smooth _).contDiffAt ((Q _).coordinates.isOpen.mem_nhds ht.1)).comp p
      (hp.restrictScalars (𝕜 := ℝ)).contDiffAt
  intro i j z hz
  have hd := (Motion.expand i j hz).1
  obtain ⟨ht,h⟩ := (S.disk i).moves (S.disk j) hd
  have hc := ((S.patch i).cross_overlap (S.patch j) R hx he hY hZ hd).1.continuousAt.tendsto
  rw [(S.patch i).cross_at (S.patch j) R hx he hY hZ
    (ball_subset_closedBall hd.1) (ball_subset_closedBall ht) h] at hc
  filter_upwards [((S.patch i).sheet_near R hx he hY hZ (ball_subset_closedBall hd.1)).2,
    hc.eventually ((S.patch j).sheet_near R hx he hY hZ (ball_subset_closedBall ht)).2]
    with p hp hq ha
  exact E.invariant _ _ _ _ hp.1 hq.1 ha.some

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
