import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCommonPlane
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbyEnergy

/-! Every relative energy of a finite family can be read on the very same plane. -/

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

set_option maxHeartbeats 1400000 in
-- The two test values depend on the restrictions to the new cover.
theorem common_height {τ : Type} [Finite τ] (f : τ → Relative.Field (U))
    (A : Relative.Curvature (U)) :
    ∀ᶠ y in 𝓝 x, ∃ (K : Plane.Cover (Fin S.size)) (v : τ → Plane.Field K),
      (∀ i j, K.weight i j = restrict y ((U).weight i j)) ∧
      (∀ i z, 0 ≤ K.weight i i z) ∧
      (∀ t i, (v t).val i = restrict y ((f t).val i)) ∧
      ∀ r s, (Display.full (f r) A (f s)).potential y =
        (K.tests.energy (A.continuous y)).height (v s).asTest (v r).asTest := by
  filter_upwards [Nearby.common_plane f (S.family_reversible R hx he hY hZ),
    eventually_all.mpr (S.family_positive R hx he hY hZ)] with y hy hn
  obtain ⟨K,v,hw,hv⟩ := hy
  have hp (i z) : 0 ≤ K.weight i i z := by rw [hw]; exact hn i z
  refine ⟨K,v,hw,hp,hv,?_⟩
  intro r s
  exact (regular_height (f r) A (f s) y).symm.trans
    (height_eq (f r) A (f s) complex_square K.tests (v s).asTest (v r).asTest y
      (fun i => hw i i) hp (hv r) (hv s))

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
