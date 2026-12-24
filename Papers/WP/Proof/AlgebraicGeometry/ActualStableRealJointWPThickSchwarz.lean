import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickRelative
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickArea

/-! Schwarz comparison on analytic arcs in the ordinary locus of an actual fibre. -/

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

open Tail SepTree.Cutting Metric

variable {P : Pieces Y d} {j : Index Y} {x : Model d}
    (hx : x ∈ (P j).coordinates.domain)

namespace MarkDisk

local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "mark" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "coords" => FramedChart.coordinates (P j)
local notation "base" => StableMarkedFamilyOver.family (P.family j)


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections


open StableReal.Joint StableReal.Joint.Surface
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus
open Deligne.Retained Deligne.Retained.Valuation

local notation "ε" => actualMarkedOpenEvaluation
local notation "e₀" => Iso.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ))


open Physical.Holonomy.Goldman.Periods.Filling
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods

open scoped Manifold UpperHalfPlane
variable {S W : Scheme.{0}} [IsAffine W] (u : W ⟶ S)
    {hr : 2 < 2 * g + n} (U : UniformizesCurves hr)
    {C : StableMarkedCurveFamily k g n} [Smooth C.prestable.projection]
    (m : C.prestable.curve ⟶ S) [IsClosedImmersion m]
    {a : ℂ → Point W} {r₀ : ℝ}

local notation "RR" => markedImage (Classical.choose (U C))
local notation "P₀" => develop hr U C

theorem arc_area (hr₀ : 0 < r₀)
    (ha : ∀ z ∈ ball (0 : ℂ) r₀, AnalyticPoints a z)
    (h : ∀ z ∈ ball (0 : ℂ) r₀, ∃ b : Surface hr C, a z ≫ u = b.point ≫ m ∧
      ∀ i, b.point ≠ C.prestable.marks i)
    (D : Disk C.prestable.projection) {t : ℂ → ℂ}
    (he : ∀ᶠ z in 𝓝 0, t z ∈ ball (0 : ℂ) D.r ∧ a z ≫ u = D.point (t z) ≫ m)
    (ht : AnalyticAt ℂ t 0) (hz : t 0 = 0) (hn : deriv t 0 ≠ 0) :
    Real.exp (hyperbolicLog hr U D 0) * Complex.normSq (deriv t 0) ≤ 8 / r₀ ^ 2 := by
  classical
  let B : ℂ → Surface hr C := fun z =>
    if h' : z ∈ ball (0 : ℂ) r₀ then (h z h').choose else parametrization hr D 0
  have hB z (h' : z ∈ ball (0 : ℂ) r₀) :
      a z ≫ u = (B z).point ≫ m ∧ ∀ i, (B z).point ≠ C.prestable.marks i := by
    rw [show B z = (h z h').choose from dite_eq_left h']
    exact (h z h').choose_spec
  apply disk_area (linearGroup (RR)) hr₀ (P₀ ∘ B) _ _ (uniformized_disk hr (P₀) D
    (mem_ball_self D.pos)) _ ht hz hn
  · intro z h'
    obtain ⟨Y',hY'⟩ := Patch.exists_at hr (Drop.forget hr) C (Collision.dimension_succ hr)
      (StableReal.atlas hr)
      (StableReal.atlas (Collision.stable_succ hr)) ⟨(B z).point,(B z).ground⟩
    change Y'.disk.point 0 = (B z).point at hY'
    obtain ⟨f,hf,hf',h₁⟩ := arc u m Y'.disk (ha _ h')
      ((isOpen_ball.eventually_mem h').mono fun v hv =>
        ⟨(B v).point,(hB v hv).1,(B v).ground⟩)
      ((hB z h').1.trans (congrArg (· ≫ m) hY'.symm))
    have hs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f z := hf.contDiffAt.contMDiffAt
    have hm := (uniformized_disk hr (P₀) Y'.disk (mem_ball_self Y'.disk.pos)).1
    apply ((hm.comp_of_eq hs hf').of_le (by simp)).congr_of_eventuallyEq
    filter_upwards [h₁,isOpen_ball.eventually_mem h'] with v hv hv'
    exact congrArg (P₀) (Surface.ext (((cancel_mono m).mp
      ((hB v hv').1.symm.trans hv.2)).trans (param_point hr Y'.disk hv.1).symm))
  · intro z h'
    apply (ordinary_iff (U C).choose).mpr
    intro i hs
    rw [← develop_mark hr U i] at hs
    exact (hB z h').2 i (congrArg Surface.point ((P₀).injective hs))
  · filter_upwards [ball_mem_nhds (0 : ℂ) hr₀,he] with z h' h''
    exact congrArg (P₀) (Surface.ext (((cancel_mono m).mp
      ((hB z h').1.symm.trans h''.2)).trans (param_point hr D h''.1).symm))

end MarkDisk

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
