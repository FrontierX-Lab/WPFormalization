import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeContinuation

/-! Fibrewise interpretation of the analytically continued Hodge transitions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas

open StableReal ComplexEtale

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "R₀" => Joint.comparisons st
local notation "Idx" => Index (families st)


namespace FramedCover

variable (U : FramedCover) (i : Idx) (z y : (P i).coordinates.domain)

open Realization

structure Defined (t : Model d) : Prop where
  inside : t ∈ (P i).coordinates.domain
  projects : (patch i z.property).param t ≫ (Chart.patch i.1 (patch i z.property).x).inc = base i t
  left : ∀ a : U.Sheets i z, (U.chart i z a).point t ≫
    (R₀ i (U.destination i z a)).span.left = (P i).coordinates.point t
  right : ∀ a : U.Sheets i z, U.position i z a t ∈ (P (U.destination i z a)).coordinates.domain ∧
    (U.chart i z a).point t ≫ (R₀ i (U.destination i z a)).span.right =
      (P (U.destination i z a)).coordinates.point (U.position i z a t)
  lands : ∀ a : U.Sheets i z, (U.framedTarget i z a).param t ≫
    (Chart.patch (U.destination i z a).1 (U.window a.1).x).inc =
      base (U.destination i z a) (U.position i z a t)
  src : ∀ a : U.Sheets i z, (U.arrow i z a).branch t ≫
    Chart.source (patch i z.property).x (U.window a.1).x = (patch i z.property).param t
  tgt : ∀ a : U.Sheets i z, (U.arrow i z a).branch t ≫
    Chart.target (patch i z.property).x (U.window a.1).x = (U.framedTarget i z a).param t
  restricts : ∀ a : U.Sheets i z,
    let A := patch i z.property
    let B := U.framedTarget i z a
    let C := U.span i z a
    ∃ v : Point (restricted A B C), v ≫ forget A B C = (U.chart i z a).point t ∧
      v ≫ transport A B C = (U.arrow i z a).branch t

theorem defined_near : ∀ᶠ t in 𝓝 z.val, U.Defined i z t := by
  let _ := U.sheetsFintype i z
  have he : ∀ᶠ t in 𝓝 z.val, ∀ a : U.Sheets i z,
      let A := patch i z.property
      let B := U.framedTarget i z a
      let C := U.span i z a
      ∃ v : Point (restricted A B C), v ≫ forget A B C = (U.chart i z a).point t ∧
        v ≫ transport A B C = (U.arrow i z a).branch t := by
    refine eventually_all.mpr fun a => ?_
    obtain ⟨s,_,hs⟩ := (U.realizes i z a).choose_spec
    exact hs.mono fun t ht => ⟨s t,ht⟩
  filter_upwards [(P i).coordinates.isOpen.mem_nhds z.property,patch_projects i z.property,
    eventually_all.mpr (fun a => (U.chart i z a).lift.projects),
    eventually_all.mpr (fun a => (U.chart i z a).side),
    eventually_all.mpr (U.framedTarget_projects i z),
    eventually_all.mpr (fun a => (U.arrow i z a).lift.projects),
    eventually_all.mpr (fun a => (U.arrow i z a).target), he] with t ht hp hl hr ha hb hc hd
  exact ⟨ht,hp,hl,fun a => (hr a).2,ha,hb,hc,hd⟩

namespace Defined

variable {U i z y} {t : Model d} (h : U.Defined i z t) (a : U.Sheets i z)

def fromFrame (h : U.Defined i z t) : Frame i t :=
  ⟨h.inside,(patch i z.property).x,(patch i z.property).param t,h.projects⟩

def toFrame (h : U.Defined i z t) : Frame (U.destination i z a) (U.position i z a t) :=
  ⟨(h.right a).1,(U.window a.1).x,(U.window a.1).param (U.position i z a t),h.lands a⟩

theorem exists_map :
    ∃ f : (P).curve i t ⟶ (P).curve (U.destination i z a) (U.position i z a t),
      ((P).comparisonOfIso h.inside (h.right a).1 f).Factors
        (R₀ i (U.destination i z a)).span ((U.chart i z a).point t) :=
  Pieces.exists_iso_of_point _ _ (h.left a) (h.right a).2

theorem frame_value {s : Model d}
    (f : (P).curve i t ⟶ (P).curve (U.destination i z a) s)
    (hs : s ∈ (P (U.destination i z a)).coordinates.domain)
    (hw : ((P).comparisonOfIso h.inside hs f).Factors
      (R₀ i (U.destination i z a)).span ((U.chart i z a).point t))
    (he : U.position i z a t = s)
    (hp : (U.window a.1).param s ≫ (Chart.patch (U.destination i z a).1 (U.window a.1).x).inc =
      base (U.destination i z a) s) :
    (U.arrow i z a).branch t = h.fromFrame.point
      (show Frame (U.destination i z a) s from
        ⟨hs,(U.window a.1).x,(U.window a.1).param s,hp⟩) f := by
  let A := patch i z.property
  let B := U.framedTarget i z a
  let C := U.span i z a
  obtain ⟨v,hv,ht⟩ := h.restricts a
  let G : Frame (U.destination i z a) s := ⟨hs,(U.window a.1).x,(U.window a.1).param s,hp⟩
  exact Frame.detected_point h.fromFrame G f (z := v) (w := (U.chart i z a).point t)
    (t := transport A B C) (v := (U.arrow i z a).branch t) hw hv (factors A B C) ht
    (h.src a) ((h.tgt a).trans (congrArg (U.window a.1).param he))

end Defined
end FramedCover
end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas
