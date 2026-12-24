import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckConductorPlot
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlain
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyCentral

/-! A smooth point has a unique component label, locally constant on analytic disks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter TopologicalSpace
open scoped Topology
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale Deligne.Split

namespace NodalPieces

variable {g n : ℕ} (C : Physical.Object g n)
variable [IsReduced C.prestable.curve] [IsNoetherian C.prestable.curve]
    [IsProper C.prestable.projection]
    {m : ℕ} (e : Fin (m + 1) ≃ IrreducibleComponent C.prestable.curve)

local notation "q" => C.prestable.projection
local notation "N" => fun t => actualIntegralSchemeNormalization (actualReducedCurveComponent (e t))
local notation "π" => actualReducedCurveComponentNormalizationMap e
local notation "ν" j:max => Sigma.ι (N) j ≫ (π)
local notation "J₀" => Fin (m + 1)
local notation "P₀" => stable_fibre C

def componentOf (x : Plain C) : J₀ := (normalized_point (q) e x.val).choose

theorem component_has_lift (x : Plain C) :
    ∃ p : Point ((N) (componentOf C e x)), p ≫ (ν (componentOf C e x)) = x.val :=
  (normalized_point (q) e x.val).choose_spec

theorem component_eq (x : Plain C) {j : J₀} (p : Point ((N) j)) (hp : p ≫ (ν j) = x.val) :
    componentOf C e x = j := by
  obtain ⟨r,hr⟩ := component_has_lift C e x
  exact normalized_index (q) (P₀).nodal e r p (by rw [hr]; exact x.property.2.1)
    (hr.trans hp.symm)

theorem component_local (a : ℂ → Plain C) (z : ℂ)
    (ha : Brody.Plot (fun w => (a w).val) z) :
    ∀ᶠ w in 𝓝 z, componentOf C e (a w) = componentOf C e (a z) := by
  obtain ⟨p,hp⟩ := component_has_lift C e (a z)
  obtain ⟨b,_,_,hb⟩ := normalized_plot (q) (P₀).nodal e p ha hp (a z).property.2.1
  exact hb.mono fun w hw => component_eq C e (a w) (b w) hw

theorem component_plot (j : J₀) (a : ℂ → Plain C) (b : ℂ → Point ((N) j))
    (he : ∀ w, b w ≫ (ν j) = (a w).val) (z : ℂ) (ha : Brody.Plot (fun w => (a w).val) z) :
    Brody.Plot b z := by
  obtain ⟨c,⟨T,hT,i,u,hu,hu'⟩,_,hc⟩ :=
    normalized_plot (q) (P₀).nodal e (b z) ha (he z) (a z).property.2.1
  refine ⟨T,hT,i,u,hu,?_⟩
  filter_upwards [hu',hc] with w hw hw'
  exact hw.trans (normalized_inj (q) (P₀).nodal e (c w) (b w)
    (by rw [hw']; exact (a w).property.2.1) (hw'.trans (he w).symm))

end NodalPieces

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
