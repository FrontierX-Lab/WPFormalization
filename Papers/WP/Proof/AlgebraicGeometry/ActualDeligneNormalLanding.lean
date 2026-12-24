import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalOverlapIso
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSubmersionAE

/-! Analytic comparison functions for the actual simultaneous projection atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable Retained.Valuation
open ComplexEtale ComplexEtale.Forget Pieces Clutch.Contract
open Filter
open scoped _root_.Topology
local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Normal
variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}

open SmoothingDensity StableMarkedFamilyOver
variable (F : Projection H Q P) (X : DetFrames P) (Y₀ : DetFrames Q)
    (hr : 2 < 2 * g + n) (hZ : chartAtlas Z)
abbrev Functions :=
  ∀ i : Index Z, Coefficient (A := Q.family i) (B := P.family (F.onIndex i))
    (dropAt H Q i) (F i).chart.span (X (F.onIndex i)) (Y₀ i) ((Q i).frames 0)
    (Q i).coordinates (F i).point

include hZ in
theorem smooth_dense (Q : Pieces Z e) (i : Index Z) :
    Dense (good (Q.family i).family : Set (Q.family i).base) := by
  let _ : Smooth (Q.family i).ground := Submersion.chart_smooth (Q i).coordinates
  exact Submersion.dense hZ (Q.family i) (Submersion.chart Q hZ i)

include hr hZ in
theorem functions_exist : Nonempty (Functions F X Y₀) := by
  refine ⟨fun i => ?_⟩
  exact (coefficient_exists (A := Q.family i) (B := P.family (F.onIndex i))
    (dropAt H Q i) (F i).chart.span (X (F.onIndex i)) (Y₀ i) ((Q i).frames 0)
    (Q i).coordinates (F i).point hr (smooth_dense hZ Q i)
    (F i).left (F i).regular).some

theorem landing (b : Functions F X Y₀) (i : Index Z) (z : Model e)
    (hz : z ∈ (Q i).coordinates.domain)
    (hu : (Q i).coordinates.point z (IsLocalRing.closedPoint ℂ) ∈ good (Q.family i).family) :
    Calibrated (dropAt H Q i) (F i).chart.span ((F i).point z) ((Q i).coordinates.point z)
      ((P (F.onIndex i)).coordinates.point (F.onChart i z))
      (X (F.onIndex i)) (Y₀ i) ((Q i).frames 0) ((b i).f z) := by
  have hb := (b i).read z hz hu
  unfold Reads at hb
  rw [(F i).left z hz,(F i).right z hz] at hb
  exact hb

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
