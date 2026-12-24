import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTransverseDisk

/-! Parametrize the fibre near a retained marking by the derivative of stabilization. -/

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

namespace Projection

open Fibre

variable {P : Pieces Y d} {Q : Pieces Z e}
    (hr : 2 < 2 * g + n) (F : Projection (stableSystem hr) Q P)


theorem centre (hZ : chartAtlas Z) (t : Fin n)
    (C : StableMarkedCurveFamily k g n) [Smooth C.prestable.projection] :
    ∃ (i : Index Z) (z : Model e), z ∈ (Q i).coordinates.domain ∧
      Nonempty (P.curve (F.onIndex i) (F.onChart i z) ⟶ C) ∧
      collides (stableSystem hr) Q i t z := by
  obtain ⟨i,z,hz,u,hu⟩ := F.fixed_exists hZ _ (C.prestable.section_eq t)
  exact ⟨i,z,hz,⟨u⟩,((F.fixed i hz u).point_eq_iff t).mp hu⟩

theorem collision_disk (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain) (t : Fin n)
    {C : StableMarkedCurveFamily k g n} [Smooth C.prestable.projection]
    (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C)
    (h : collides (stableSystem hr) Q i t z)
    (hs : Function.Surjective (fderiv ℂ (F.onChart i) z)) :
    ∃ a : ℂ → Model e, ContDiff ℝ ∞ a ∧ AnalyticAt ℂ a 0 ∧ a 0 = z ∧
      (∀ w, a w ∈ (Q i).coordinates.domain) ∧
      F.onChart i ∘ a =ᶠ[𝓝 0] (fun _ => F.onChart i z) ∧
      F.density i t ∘ a =ᶠ[𝓝 0] id ∧
      ∀ᶠ y in 𝓝 z, F.onChart i y = F.onChart i z → a (F.density i t y) = y := by
  have h0 := (F.zero_iff hr i t hz).mpr h
  obtain ⟨v,hv,hw⟩ := F.vertical hr hY hZ i hz t u h0
  exact Transverse.disk he (F.analytic i z hz) (F.analytic_density i t z hz) h0 hs v hv hw
    ((Q i).coordinates.isOpen.mem_nhds hz)

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
