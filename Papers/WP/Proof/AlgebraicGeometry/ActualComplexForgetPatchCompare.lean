import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchCollar

/-! Moving between the position coordinates by a local analytic inverse on the second disk. -/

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

variable {j : Index Y} {x : Model d} (D : Patch F (P.curve j x))
    (E : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)


variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
  [Smooth (P.curve j x).prestable.projection]


include R hx he hY hZ

variable [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "H₀" => familyPoint D R hx he hY hZ

local notation "H₁" => familyPoint E R hx he hY hZ
local notation "K₁" => recover E R hx he hY hZ

def bridge : Model d × ℂ → Model d × ℂ := (K₁) ∘ (H₀)

local notation "T" => bridge D E R hx he hY hZ

omit [∀ a, SmoothOfRelativeDimension d (Y a).ground] in
theorem compare_points {z t : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (ht : t ∈ closedBall (0 : ℂ) E.disk.r) (h : D.disk.point z = E.disk.point t) :
    (H₀) (x,z) = (H₁) (x,t) := by
  rw [D.family_at R hx he hY hZ hz,E.family_at R hx he hY hZ ht,h]

theorem bridge_at {z t : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (ht : t ∈ closedBall (0 : ℂ) E.disk.r) (h : D.disk.point z = E.disk.point t) :
    (T) (x,z) = (x,t) := by
  rw [bridge,Function.comp_apply,D.compare_points E R hx he hY hZ hz ht h]
  exact (E.recover_near R hx he hY hZ ht).eq_of_nhds

theorem bridge_near {z t : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (ht : t ∈ closedBall (0 : ℂ) E.disk.r) (h : D.disk.point z = E.disk.point t) :
    AnalyticAt ℂ (T) (x,z) ∧ (H₁) ∘ (T) =ᶠ[𝓝 (x,z)] (H₀) := by
  obtain ⟨U,hU,u,hu,A,p,hp,hp',hi,hg⟩ := E.neighborhood R hx he hY hZ ht
  have hb := D.compare_points E R hx he hY hZ hz ht h
  obtain ⟨f,hf,hf₀,hg'⟩ := D.read_family R hx he hY hZ u A hz hg.self_of_nhds.1
    (hb.trans hg.self_of_nhds.2.symm)
  rw [← hf₀] at hi
  let m := p.symm ∘ f
  have hm : AnalyticAt ℂ m (x,z) := hi.comp hf
  have hm₀ : m (x,z) = (x,t) := by
    rw [show m = ⇑p.symm ∘ f from rfl,
    Function.comp_apply,hf₀,p.left_inv hp]
  have htm : Tendsto m (𝓝 (x,z)) (𝓝 (x,t)) := hm₀ ▸ hm.continuousAt
  have hpf : f (x,z) ∈ p.target := by rw [hf₀]; exact p.map_source hp
  have he' : (H₁) ∘ m =ᶠ[𝓝 (x,z)] (H₀) := by
    filter_upwards [htm.eventually hg,hg',
      hf.continuousAt.eventually (p.open_target.eventually_mem hpf)] with y hy hy' hy''
    have h' : p (m y) = f y := p.right_inv hy''
    rw [Function.comp_apply,← hy.2,h',hy'.2]
  have hm' : m =ᶠ[𝓝 (x,z)] (T) := by
    filter_upwards [he',htm.eventually (E.recover_near R hx he hY hZ ht)] with y hy hr
    rw [bridge,Function.comp_apply,← hy]
    exact hr.symm
  exact ⟨hm.congr hm',((hm'.symm.fun_comp (H₁))).trans he'⟩
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
