import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchMotion

/-! A relative partition on the genuine moving family, without any transition-map input. -/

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

def motion : S.Motion (Hermitian.J d) x where
  shift i j := (S.patch i).movingChange (S.patch j) R hx he hY hZ
  central _ _ := rfl
  cocycle i j l _ h _ := (S.patch i).cross_cocycle (S.patch j) R hx he hY hZ (S.patch l) h

def familyCover : Relative.Cover (Fin S.size) (Hermitian.J d) x :=
  (S.motion R hx he hY hZ).relativeCover

local notation "U" => familyCover S R hx he hY hZ

theorem family_weight (i j : Fin S.size) (z : ℂ) :
    (U).weight i j (x,z) = S.weight i j z :=
  (S.motion R hx he hY hZ).at_centre i j z

theorem family_change (i j : Fin S.size) :
    ((U).change i j).coord = (S.disk i).small.change (S.disk j).small := rfl

theorem family_position (i j : Fin S.size) {z : ℂ}
    (hz : z ∈ ((U).change i j).coord.source) :
    (S.patch j).familyPoint R hx he hY hZ ∘ ((U).change i j).F =ᶠ[𝓝 (x,z)]
      (S.patch i).familyPoint R hx he hY hZ :=
  ((S.patch i).cross_overlap (S.patch j) R hx he hY hZ (Motion.expand i j hz).1).2
end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
