import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchSection
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchAmbient

/-! Lift the observed point to any fixed open neighbourhood of the base
chart. Both its base point and its full position are preserved by the
actual disk changes, without choosing an automorphism of a fibre. -/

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
    (D : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

variable {T : Scheme.{0}} (p : T ⟶ (P.family j).base)
    (s : Model d → Point T)
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))

include hs in
theorem observed_over {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    ∀ᶠ v in 𝓝 (D.a z), D.observed R hx v ≫ pr = s (D.ambient R hx v).1 ≫ p := by
  have ht := (D.ambient_analytic R hx hz).continuousAt.tendsto
  rw [D.ambient_at R hx hz] at ht
  filter_upwards [D.route_base R hx hz,ht.eventually
    ((continuous_fst.tendsto (x,z)).eventually hs)] with v hv hy
  exact (Category.assoc _ _ _).trans (hv.trans hy.symm)

def central (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) D.disk.r) : Point (pullback pr p) :=
  pullback.lift (D.observed R hx (D.a z)) (s x) (by
    have h := (D.observed_over R hx p s hs hz).self_of_nhds
    rw [D.ambient_at R hx hz] at h
    exact h)

open scoped Classical in
def lifted (v : Model e) : Point (pullback pr p) :=
  if h : D.observed R hx v ≫ pr = s (D.ambient R hx v).1 ≫ p then
    pullback.lift (D.observed R hx v) (s (D.ambient R hx v).1) h
  else D.central R hx p s hs 0 (mem_closedBall_self D.disk.pos.le)

local notation "t" => lifted D R hx p s hs

theorem lifted_near {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    ∀ᶠ v in 𝓝 (D.a z), (t) v ≫ pullback.fst pr p = D.observed R hx v ∧
      (t) v ≫ pullback.snd pr p = s (D.ambient R hx v).1 := by
  filter_upwards [D.observed_over R hx p s hs hz] with v hv
  rw [lifted,dite_eq_left hv]
  exact ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

theorem lifted_at {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    (t) (D.a z) ≫ pullback.fst pr p = D.disk.point z ≫ pullback.fst pr
      ((P j).coordinates.point x) ∧ (t) (D.a z) ≫ pullback.snd pr p = s x := by
  obtain ⟨h,h'⟩ := (D.lifted_near R hx p s hs hz).self_of_nhds
  rw [D.ambient_at R hx hz] at h'
  exact ⟨h.trans (D.observed_at R hx hz),h'⟩

variable [IsOpenImmersion p]

theorem lifted_analytic {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    AnalyticPoints (t) (D.a z) := by
  have h := D.lifted_near R hx p s hs hz
  obtain ⟨b,hb,he⟩ := D.observed_lift R hx (pullback.fst pr p) hz _ h.self_of_nhds.1
  have hh : b =ᶠ[𝓝 (D.a z)] (t) := by
    filter_upwards [he,h] with v hv hv'
    exact (cancel_mono (pullback.fst pr p)).mp (hv.trans hv'.1.symm)
  unfold AnalyticPoints RegularNear at *
  filter_upwards [hb,hh.eventuallyEq_nhds] with v hv he'
  intro r
  apply (hv r).congr
  filter_upwards [he'] with w hw
  rw [hw]

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
