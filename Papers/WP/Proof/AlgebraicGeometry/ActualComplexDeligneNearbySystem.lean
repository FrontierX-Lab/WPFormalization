import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskFamilyCover
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbyCover

/-! The actual patch changes are reversible as germs over the moving base. -/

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

local notation "U" => familyCover S R hx he hY hZ


theorem family_reversible : Relative.Nearby.Reversible (U) := by
  intro i j z hz
  have h := (Motion.expand i j hz).1
  refine ⟨((S.patch i).cross_overlap (S.patch j) R hx he hY hZ h).1,?_,
    (S.motion R hx he hY hZ).transport i j j hz,?_⟩
  · have hs := ((S.patch i).cross_cocycle (S.patch j) R hx he hY hZ (S.patch i) h).symm
    have ht := (S.patch i).recover_near R hx he hY hZ (ball_subset_closedBall h.1)
    filter_upwards [hs,ht] with p hp hp'
    have h₂ := congrArg Prod.snd hp'
    exact hp.trans (Prod.ext rfl h₂)
  rw [((U).change i j).fibre z hz]
  exact ((U).change i j).coord.map_source hz

theorem family_plane (f g : Relative.Field (U)) :
    ∀ᶠ y in 𝓝 x, ∃ K : Plane.Cover (Fin S.size), Relative.Nearby.FitsPlane f g y K :=
  Relative.Nearby.plane_near f g (S.family_reversible R hx he hY hZ)

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
