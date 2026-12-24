import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchMotion
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchSmoothOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchObserved

/-! The lifted charts on a moving overlap classify isomorphic pointed curves. -/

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

include R hx he hY hZ in
theorem agrees_near {z : ℂ} (hz : z ∈ D.disk.overlap E.disk) :
    ∀ᶠ w in 𝓝 (x,z), Nonempty (Q.curve D.i ((S₀) w) ⟶ Q.curve E.i ((S₁) ((N) w))) := by
  obtain ⟨ha,hb⟩ := D.cross_overlap E R hx he hY hZ hz
  obtain ⟨ht,h⟩ := D.disk.moves E.disk hz
  have hd := ball_subset_closedBall hz.1
  have he' := ball_subset_closedBall ht
  have ht' := ha.continuousAt.tendsto
  rw [D.cross_at E R hx he hY hZ hd he' h] at ht'
  filter_upwards [D.observes_near R hx he hY hZ hd,
    ht'.eventually (E.observes_near R hx he hY hZ he'),hb,
    (continuous_fst.tendsto (x,z)).eventually (smooth_near hx inferInstance)] with w h₁ h₂ h₃ hs
  rw [Function.comp_apply] at h₃
  rw [h₃] at h₂
  exact identified hs.2 h₁ h₂
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
