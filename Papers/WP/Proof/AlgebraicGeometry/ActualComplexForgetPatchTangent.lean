import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchAmbient
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchPotential
/-! Transport tangent vectors from an ambient chart to any incident moving disk. -/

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

variable (D : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]

local notation "S₀" => sheet D R hx he hY hZ
local notation "H₀" => familyPoint D R hx he hY hZ

variable (E : Patch F (P.curve j x)) [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "N" => cross D E R hx he hY hZ
local notation "S₁" => sheet E R hx he hY hZ

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} {B : Q.Pairs} (m : Hermitian.Metric (line B l))

include R hx he hY hZ

def transit : Model e → Model d × ℂ := (N) ∘ D.ambient R hx

local notation "T" => transit D R hx he hY hZ E

omit [∀ i, LocallyOfFiniteType (Z i).ground] in
theorem transit_at {t : ℂ} (ht : t ∈ ball (0 : ℂ) E.disk.r)
    (h : D.disk.point 0 = E.disk.point t) : (T) (D.a 0) = (x,t) := by
  have hd : (0 : ℂ) ∈ closedBall (0 : ℂ) D.disk.r := mem_closedBall_self D.disk.pos.le
  rw [transit,Function.comp_apply,D.ambient_at R hx hd]
  exact D.cross_at E R hx he hY hZ hd (ball_subset_closedBall ht) h

omit [∀ i, LocallyOfFiniteType (Z i).ground] in
theorem transit_analytic {t : ℂ} (ht : t ∈ ball (0 : ℂ) E.disk.r)
    (h : D.disk.point 0 = E.disk.point t) : AnalyticAt ℂ (T) (D.a 0) := by
  have hd : (0 : ℂ) ∈ closedBall (0 : ℂ) D.disk.r := mem_closedBall_self D.disk.pos.le
  apply AnalyticAt.comp _ (D.ambient_analytic R hx hd)
  rw [D.ambient_at R hx hd]
  exact (D.cross_chart E R hx he hY hZ hd (ball_subset_closedBall ht) h).1

theorem transit_read {t : ℂ} (ht : t ∈ ball (0 : ℂ) E.disk.r)
    (h : D.disk.point 0 = E.disk.point t) (u v : Model e) :
    hessian (Hermitian.J e) (logMetric m D.i) u v (D.a 0) =
      readMetric m E.i (S₁) (x,t) (fderiv ℝ (T) (D.a 0) u) (fderiv ℝ (T) (D.a 0) v) := by
  have hd : (0 : ℂ) ∈ closedBall (0 : ℂ) D.disk.r := mem_closedBall_self D.disk.pos.le
  have ho : (0 : ℂ) ∈ D.disk.overlap E.disk := ⟨mem_ball_self D.disk.pos,t,ht,h⟩
  have hC := D.cross_at E R hx he hY hZ hd (ball_subset_closedBall ht) h
  have ha := D.ambient_analytic R hx hd
  have hb := D.ambient_at R hx hd
  have hs := (D.sheet_near R hx he hY hZ hd).1
  have hn := (D.cross_overlap E R hx he hY hZ ho).1
  let L := fderiv ℝ (D.ambient R hx) (D.a 0)
  have hh : (fderiv ℝ (S₀) (x,0)).comp L = ContinuousLinearMap.id ℝ _ := by
    have heq := (D.sheet_ambient R hx he hY hZ hd).fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (show DifferentiableAt ℝ (S₀) (D.ambient R hx (D.a 0)) by
      rw [hb]; exact hs.differentiableAt.restrictScalars ℝ)
      (ha.differentiableAt.restrictScalars ℝ),hb,fderiv_id] at heq
    exact heq
  have eq := D.match_metric R hx he hY hZ E m ho (L u) (L v)
  rw [hC,readMetric,D.sheet_at R hx he hY hZ hd,← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply,hh] at eq
  rw [transit,fderiv_comp _ (show DifferentiableAt ℝ (N) (D.ambient R hx (D.a 0)) by
    rw [hb]; exact hn.differentiableAt.restrictScalars ℝ)
    (ha.differentiableAt.restrictScalars ℝ),hb]
  exact eq
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
