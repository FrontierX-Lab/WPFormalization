import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbyWeight

/-! The full relative display is the symmetric energy of actual nearby planes. -/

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


open Relative Relative.Density
variable (f t : Relative.Field (familyCover S R hx he hY hZ))
    (A : Relative.Curvature (familyCover S R hx he hY hZ))

set_option maxHeartbeats 1400000 in
-- The equality unfolds both the relative and plane integral on the actual finite system.
theorem family_energy :
    ∀ᶠ y in 𝓝 x, ∃ (K : Plane.Cover (Fin S.size)) (u v : Plane.Field K),
      (∀ i j, K.weight i j = restrict y ((U).weight i j)) ∧
      (∀ i z, 0 ≤ K.weight i i z) ∧
      (∀ i, u.val i = restrict y (f.val i)) ∧
      (∀ i, v.val i = restrict y (t.val i)) ∧
      (Display.full f A t).potential y =
        (K.tests.energy (A.continuous y)).height v.asTest u.asTest := by
  filter_upwards [S.family_plane R hx he hY hZ f t,
    eventually_all.mpr (S.family_positive R hx he hY hZ)] with y hy hn
  obtain ⟨K,hw,u,v,hu,hv⟩ := hy
  have hp (i z) : 0 ≤ K.weight i i z := by rw [hw]; exact hn i z
  refine ⟨K,u,v,hw,hp,hu,hv,?_⟩
  exact (regular_height f A t y).symm.trans
    (height_eq f A t complex_square K.tests v.asTest u.asTest y
      (fun i => hw i i) hp hu hv)

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
