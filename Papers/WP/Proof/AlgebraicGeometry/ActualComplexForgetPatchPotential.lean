import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetReadMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeCutoff
/-! A smooth representative along a closed disk and invariance under displacement. -/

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

omit [∀ a, SmoothOfRelativeDimension d (Y a).ground] in
theorem potential :
    ∃ g : Model d × ℂ → ℝ, ContDiff ℝ ∞ g ∧ ∀ z ∈ closedBall (0 : ℂ) D.disk.r,
      ∀ u v, hessian (prodJ (Hermitian.J d)) g u v (x,z) =
        readMetric m D.i (S₀) (x,z) u v := by
  let K := ({x} : Set (Model d)) ×ˢ closedBall (0 : ℂ) D.disk.r
  have hk : IsCompact K := isCompact_singleton.prod (isCompact_closedBall _ _)
  have hp : ∀ w ∈ K, ∀ᶠ p in 𝓝 w, ContDiffAt ℝ ∞ (logMetric m D.i ∘ (S₀)) p := by
    rintro ⟨w,z⟩ ⟨hw,hz⟩
    change w = x at hw
    subst w
    obtain ⟨ha,hb⟩ := D.sheet_near R hx he hY hZ hz
    filter_upwards [ha.eventually_analyticAt,hb] with p h₁ h₂
    exact (log_smooth m h₂.1).comp p (h₁.contDiffAt.restrict_scalars ℝ)
  obtain ⟨g,hg,_,heq⟩ := Relative.local_extension hk _ hp
  refine ⟨g,hg,?_⟩
  intro z hz u v
  obtain ⟨ha,hb⟩ := D.sheet_near R hx he hY hZ hz
  exact read_as_hessian m ha hb.self_of_nhds.1 hg.contDiffAt (heq _ ⟨rfl,hz⟩) u v

theorem match_metric {z : ℂ} (hz : z ∈ D.disk.overlap E.disk) (u v : Model d × ℂ) :
    readMetric m D.i (S₀) (x,z) u v =
      readMetric m E.i (S₁) ((N) (x,z)) (fderiv ℝ (N) (x,z) u) (fderiv ℝ (N) (x,z) v) := by
  obtain ⟨a,hi,hj,ha,hg⟩ := D.branch_near R hx he hY hZ E B hz
  obtain ⟨ht,h⟩ := D.disk.moves E.disk hz
  have hd := ball_subset_closedBall hz.1
  have he' := ball_subset_closedBall ht
  have hc := D.cross_at E R hx he hY hZ hd he' h
  refine (read_change m (D.sheet_near R hx he hY hZ hd).1 a hi hj ha hg u v).trans
    (read_comp m ?_ (D.cross_overlap E R hx he hY hZ hz).1 u v)
  rw [hc]
  exact (E.sheet_near R hx he hY hZ he').1
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
