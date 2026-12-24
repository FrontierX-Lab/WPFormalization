import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreNativeValue

/-! The moving family point stays off each old section near a regular unmarked point. -/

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

open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {j : Index Y} {x : Model d}
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "H" i => Patch.familyPoint (S.patch i) R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "mark" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "coords" => FramedChart.coordinates (P j)


include R hx he hY hZ in
omit [∀ a, SmoothOfRelativeDimension d (Y a).ground] in
theorem avoids_mark (i : Fin S.size) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (S.disk i).r)
    (t : Fin n) (hne : (S.disk i).point z ≠ (P.curve j x).prestable.marks t) :
    ∀ᶠ q in 𝓝 (x,z), (H i) q ≠ (coords).point q.1 ≫ (mark) t := by
  let D := S.patch i
  let _ := (R (F.onIndex D.i) j).affine
  let _ := (P (F.onIndex D.i)).affine
  let _ := (P j).affine
  let _ := (P.family j).family.prestable.proper
  apply le_principal_iff.mp
  apply le_iff_ultrafilter.mpr
  intro l hl
  apply le_principal_iff.mpr
  by_contra hn
  have hh := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  have ht := (continuous_fst.tendsto (x,z)).mono_left hl
  have ha : PointLimit (fun q : Model d × ℂ => (coords).point q.1) (l : Filter _) ((coords).point
    x) :=
    fun r => (((coords).analytic x hx).self_of_nhds r).continuousAt.tendsto.comp ht
  have h : (H i) (x,z) = (coords).point x ≫ (mark) t :=
    separated_pair_limit (pr) (D.place R) ((mark) t)
      (D.route_limit R hx he hY hZ hz (tendsto_id.mono_left hl)) ha
      (hh.mono fun _ he' => not_not.mp he')
  rw [(S.patch i).family_at R hx he hY hZ hz] at h
  have hm : (P.curve j x).prestable.marks t ≫ pullback.fst (pr) ((coords).point x) =
      (coords).point x ≫ (mark) t := pullback.lift_fst _ _ _
  exact hne (pullback.hom_ext (h.trans hm.symm)
    (((S.disk i).ground_eq hz).trans ((P.curve j x).prestable.section_eq t).symm))
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
