import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSeparatedLimit

/-! Distinct central parameters stay separated in the moving family. -/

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
    (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)


variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
  [Smooth (P.curve j x).prestable.projection]


include R hx he hY hZ



local notation "H₀" => familyPoint D R hx he hY hZ

local notation "S₀" => sheet D R hx he hY hZ

theorem route_limit {I : Type} {l : Filter I} {u : I → Model d × ℂ} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) D.disk.r) (hu : Tendsto u l (𝓝 (x, z))) :
    PointLimit (fun a => D.route R hx ((S₀) (u a))) l (D.route R hx ((S₀) (x, z))) := by
  have hf := (D.sheet_near R hx he hY hZ hz).1
  have ha : AnalyticPoints (D.route R hx) ((S₀) (x, z)) := by
    rw [D.sheet_at R hx he hY hZ hz]
    exact D.route_analytic R hx hz
  intro r
  exact (ha.self_of_nhds r).continuousAt.tendsto.comp (hf.continuousAt.tendsto.comp hu)

theorem separate {z t : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (ht : t ∈ closedBall (0 : ℂ) D.disk.r) (hne : z ≠ t) :
    ∀ᶠ y in 𝓝 ((x, z),(x, t)), (H₀) y.1 ≠ (H₀) y.2 := by
  let _ := (R (F.onIndex D.i) j).affine
  let _ := (P (F.onIndex D.i)).affine
  let _ := (P.family j).family.prestable.proper
  apply le_principal_iff.mp
  apply le_iff_ultrafilter.mpr
  intro l hl
  apply le_principal_iff.mpr
  by_contra hn
  have hh := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  have ha := (continuous_fst.tendsto ((x, z),(x, t))).mono_left hl
  have hb := (continuous_snd.tendsto ((x, z),(x, t))).mono_left hl
  have h : (H₀) (x, z) = (H₀) (x, t) :=
    separated_limit (P.family j).family.prestable.projection (D.place R)
      (D.route_limit R hx he hY hZ hz ha) (D.route_limit R hx he hY hZ ht hb)
      (hh.mono fun _ he' => not_not.mp he')
  rw [D.family_at R hx he hY hZ hz,D.family_at R hx he hY hZ ht] at h
  apply hne
  apply D.disk.inj hz ht
  apply pullback.hom_ext h
  exact (D.disk.ground_eq hz).trans (D.disk.ground_eq ht).symm
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
