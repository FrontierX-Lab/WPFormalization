import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickSchwarz

/-! The vertical parameter test on a fixed disk gives a lower bound for the psi weight. -/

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


variable {B : Scheme.{0}} (F : StableMarkedCurveFamily B g (n + 1))
    (r : unit B ≅ markedCotangent F 0) {W : F.prestable.curve.Opens}
    (v : Γ(ideal (F.prestable.marks 0), W)) (p : Point B)

local notation "σ" => F.prestable.marks 0
local notation "G" => cartesianStableFamily F p
local notation "τ" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable (G)) 0
local notation "f" => pullback.fst F.prestable.projection p
local notation "l₀" => fibreFrame p r


open Physical.Holonomy.Goldman.Periods WP.V5.Local.BorderedWP
theorem unit_derivative (hp : ⊤ ≤ p ⁻¹ᵁ ((σ) ⁻¹ᵁ W))
    (A : AtMark (G)) (c : Retained.Chart (G) 0) (hc : c.U.val ≤ f ⁻¹ᵁ W)
    {t : ℂ → ℂ} (ht : AnalyticAt ℂ t 0) (hz : t 0 = 0)
    (he : ∀ᶠ z in 𝓝 0, ∃ h : ⊤ ≤ A.D.point (t z) ⁻¹ᵁ (f ⁻¹ᵁ W),
      ε (A.D.point (t z) ≫ f) W h ((inclusion (σ)).app W v) = z) :
    ε p ((σ) ⁻¹ᵁ W) hp (coefficient F r v) * A.frameValue c (l₀) * deriv t 0 = 1 := by
  let s := (f).appLE W c.U.val hc ((inclusion (σ)).app W v)
  have hh := ht.continuousAt.tendsto
  rw [hz] at hh
  have h₀ := mem_closedBall_self (x := (0 : ℂ)) A.D.pos.le
  have hq : A.D.readOn s ∘ t =ᶠ[𝓝 0] id := by
    filter_upwards [he,hh.eventually (A.D.on_open h₀ (A.inside c))] with z hz' hv
    obtain ⟨h,ht'⟩ := hz'
    rw [Function.comp_apply,A.D.readOn_eq _ hv]
    refine Eq.trans ?_ ht'
    exact congrArg (e₀) (ConcreteCategory.congr_hom
      ((A.D.point (t z)).appLE_comp_appLE (f) W c.U.val ⊤ hc hv) ((inclusion (σ)).app W v))
  have hd : DifferentiableAt ℂ (A.D.readOn s) (t 0) := by
    rw [hz]
    exact (A.D.analytic_readOn s h₀ (A.inside c)).differentiableAt
  have hq' := hq.deriv_eq
  rw [deriv_comp 0 hd ht.differentiableAt,hz,deriv_id] at hq'
  rw [← coefficient_jet F r v p hp A c hc]
  exact hq'

end MarkDisk

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
