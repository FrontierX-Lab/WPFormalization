import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneDisplay

/-! The ratio of two upper cotangent metrics restricts to a plane field on every smooth fibre. -/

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

include R hx he hY hZ

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} {B : Q.Pairs} (m n' : Hermitian.Metric (line B l))


local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ


open StableReal.Joint.Physical.Liouville
open StableReal.Joint.Physical.Boundary.Variation
open Relative.Density

local notation "I" i => Patch.i (S.patch i)
local notation "K" i => closedBall (0 : ℂ) (Disk.r (S.disk i))

def logRatio (i : Fin S.size) (z : ℂ) : ℝ :=
  logMetric n' (I i) ((L i) (x, z)) - logMetric m (I i) ((L i) (x, z))

theorem logRatio_change (i j : Fin S.size) (z : ℂ)
    (hz : z ∈ (S.disk i).overlap (S.disk j)) :
    S.logRatio R hx he hY hZ m n' i z =
      S.logRatio R hx he hY hZ m n' j ((S.disk i).transfer (S.disk j) z) := by
  obtain ⟨a, hi, hj, ha, hg⟩ := (S.patch i).branch_near R hx he hY hZ (S.patch j) B hz
  obtain ⟨ht, h⟩ := (S.disk i).moves (S.disk j) hz
  have hc := (S.patch i).cross_at (S.patch j) R hx he hY hZ
    (ball_subset_closedBall hz.1) (ball_subset_closedBall ht) h
  have hh := hg.self_of_nhds
  rw [Function.comp_apply, Function.comp_apply, hc] at hh
  unfold logRatio logMetric
  have hv (r : Hermitian.Metric (line B l)) :
      r.normSq a.i ((L i) (x, z)) = Complex.normSq ((line B l).changeFrame a ((L i) (x, z))) *
        r.normSq a.j (a.branch.change ((L i) (x, z))) := r.compatible a _ ha
  rw [← hi, ← hj, ← hh, hv, hv,
    Real.log_mul ((Complex.normSq_pos.mpr ((line B l).nonzero _ _ ha)).ne')
      (n'.positive _ _ (a.branch.target (a.branch.change.map_source ha))).ne',
    Real.log_mul ((Complex.normSq_pos.mpr ((line B l).nonzero _ _ ha)).ne')
      (m.positive _ _ (a.branch.target (a.branch.change.map_source ha))).ne',
    add_sub_add_left_eq_sub]

theorem ratio_field {A D : Relative.Curvature (U)}
    (ha : S.Framed R hx he hY hZ m A) (hd : S.Framed R hx he hY hZ n' D) :
    ∃ u : Plane.Field (fibre (U)),
      (∀ i z, z ∈ (K i) → u.val i z = S.logRatio R hx he hY hZ m n' i z) ∧
      ∀ i z, D.vertical x i z - A.vertical x i z = hessian Radial.J (u.val i) 1 Complex.I z := by
  obtain ⟨a, h₁, he₁, hA⟩ := ha
  obtain ⟨b, h₂, he₂, hD⟩ := hd
  let v i := (Relative.restrict x (b i)) - (Relative.restrict x (a i))
  have hv (i z) (hz : z ∈ (K i)) : v i z = S.logRatio R hx he hY hZ m n' i z :=
    congrArg₂ (· - ·) (he₂ i z hz).self_of_nhds (he₁ i z hz).self_of_nhds
  have h₃ (i) : ContDiff ℝ ∞ (Relative.restrict x (b i)) :=
    (h₂ i).comp (contDiff_const.prodMk contDiff_id)
  have h₄ (i) : ContDiff ℝ ∞ (Relative.restrict x (a i)) :=
    (h₁ i).comp (contDiff_const.prodMk contDiff_id)
  have hg i j z (hz : z ∈ ((U).change i j).coord.source) :
      v i z = v j (((U).change i j).coord z) := by
    have hy := (Motion.expand i j hz).1
    obtain ⟨ht, _⟩ := (S.disk i).moves (S.disk j) hy
    change v i z = v j ((S.disk i).small.transfer (S.disk j).small z)
    rw [← (Motion.expand i j hz).2]
    rw [hv _ _ (ball_subset_closedBall hy.1), hv _ _ (ball_subset_closedBall ht)]
    exact S.logRatio_change R hx he hY hZ m n' i j z hy
  refine ⟨⟨v, fun i => (h₃ i).sub (h₄ i), hg⟩, hv, ?_⟩
  intro i z
  change D.vertical x i z - A.vertical x i z = Plane.dd (v i) z
  rw [Plane.sub (h₃ i) (h₄ i), Plane.dd, Plane.dd, restrict_hessian x (Hermitian.J d) (h₂ i),
    restrict_hessian x (Hermitian.J d) (h₁ i)]
  unfold Relative.Curvature.vertical Relative.restrict
  rw [hD, hA]
  rfl

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
