import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchSeparation

/-! One inverse for the moving position on a neighborhood of the closed central disk. -/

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

variable [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "H₀" => familyPoint D R hx he hY hZ

theorem neighborhood_injective :
    ∃ V, IsOpen V ∧ ({x} : Set (Model d)) ×ˢ closedBall (0 : ℂ) D.disk.r ⊆ V ∧
      Set.InjOn (H₀) V := by
  let K := ({x} : Set (Model d)) ×ˢ closedBall (0 : ℂ) D.disk.r
  have hc : IsCompact K := isCompact_singleton.prod (isCompact_closedBall _ _)
  have ha : ∀ t ∈ K ×ˢ K, ∀ᶠ y in 𝓝 t, (H₀) y.1 = (H₀) y.2 → y.1 = y.2 := by
    rintro ⟨⟨a,z⟩,⟨b,w⟩⟩ ⟨⟨ha,hz⟩,⟨hb,hw⟩⟩
    obtain rfl : a = x := ha
    obtain rfl : b = a := hb
    by_cases h : z = w
    · subst w
      obtain ⟨V,hV,h⟩ := D.locally_injective R hx he hY hZ hz
      filter_upwards [prod_mem_nhds hV hV] with y hy
      exact fun hy' => h hy.1 hy.2 hy'
    filter_upwards [D.separate R hx he hY hZ hz hw h] with y hy
    exact fun hy' => (hy hy').elim
  rw [← eventually_nhdsSet_iff_forall,hc.nhdsSet_prod_eq hc] at ha
  have hv : ∃ V ∈ 𝓝ˢ K, Set.InjOn (H₀) V := eventually_prod_self_iff.mp ha
  obtain ⟨V,hV,h⟩ := hv
  obtain ⟨W,ho,hw,hi⟩ := mem_nhdsSet_iff_exists.mp hV
  exact ⟨W,ho,hw,h.mono hi⟩

def recover : Point (P.family j).family.prestable.curve → Model d × ℂ :=
  Function.invFunOn (H₀) (D.neighborhood_injective R hx he hY hZ).choose

theorem recover_near {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    D.recover R hx he hY hZ ∘ (H₀) =ᶠ[𝓝 (x, z)] id := by
  obtain ⟨ho,hs,hi⟩ := (D.neighborhood_injective R hx he hY hZ).choose_spec
  filter_upwards [ho.eventually_mem (hs ⟨rfl,hz⟩)] with p hp
  exact hi.leftInvOn_invFunOn hp
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
