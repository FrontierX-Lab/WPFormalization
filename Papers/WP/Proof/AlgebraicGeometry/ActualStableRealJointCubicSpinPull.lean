import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinCoordinate

/-! Lift a holomorphic vector field on the stabilized fibre through the actual forgetful map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

attribute [local instance] finiteType
open scoped Real ComplexConjugate
open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric Surface.Variation

local notation "h₄" => stable_succ hr
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedMetric h₄)
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g (n + 1)
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (stable_succ hr))}
    {x : Model (WP.dimension g (n + 1))}
    (hx : x ∈ (source hr i).coordinates.domain)
    [Smooth ((domains (stable_succ hr)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (stable_succ hr))
      ((domains (stable_succ hr)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "h₀" => spin_domain hr hx
local notation "D" => System.patch S k
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ h₀ D₄ (atlas h₄) (atlas h₅)
local notation "J₄" => Hermitian.J d₄
local notation "Z₄" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)
local notation "φ₄" => leafLog N₄ h₀ S k
local notation "Δ" => Liouville.mirror ((1, Complex.I) : ℂ × ℂ)

local notation "F₄" => forget hr
local notation "j₄" => Projection.onIndex (F₄) i
local notation "W" => Model (WP.dimension g n)
local notation "T" => PointedPrestableFamily.curve
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family
    (Pieces.family (domains hr) j₄)))
local notation "H₄" => System.FamilyGerm (P := domains hr) (j := j₄)
local notation "G" => spinImage hr hx S k
local notation "P₀" => spinPosition hr (i := i)

set_option maxHeartbeats 1200000 in
-- Choose a disc where the derivative of the stabilization is a unit.
theorem spin_speed_pull (ht : (S.disk k).point 0 = (Y).prestable.marks 0)
    {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    {J : W × ℂ → Point T} {c : Point T → W × ℂ} {p : W × ℂ}
    (hc : H₄ J c p) (he : (G) (x, 0) = J p)
    {B : ℂ → ℂ} (ha : AnalyticAt ℂ B (c ((P₀) x)).2)
    (hb : B (c ((P₀) x)).2 = (fderiv ℂ (c ∘ (P₀)) x u).2) :
    let X := fun w : ℂ => (c ((G) (x, w))).2
    let b := fun w => B (X w) / deriv X w
    AnalyticAt ℂ b 0 ∧ b 0 = spinSpeed hr hx S k u := by
  obtain ⟨hf,hn,hd⟩ := spin_speed_chart hr hx S k ht hu hc he
  obtain ⟨σ,_,hz,hσ,_⟩ := leaf_section h₀ S k 0 ht
  have h₁ := hσ.self_of_nhds
  rw [hz] at h₁
  have h₂ : (G) (x, 0) = (P₀) x := by
    change (F₄).total i x (H (x, 0)) = _
    rw [h₁]
    exact total_zero hr hx
  intro X b
  have hx' : X 0 = (c ((P₀) x)).2 := by unfold X; rw [h₂]
  have hg : AnalyticAt ℂ X 0 :=
    analyticAt_snd.comp (hf.comp (analyticAt_const.prod analyticAt_id))
  have hi := hf.differentiableAt.hasFDerivAt.snd.comp 0
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) x (0 : ℂ))
  have hd₁ : deriv X 0 = (fderiv ℂ (c ∘ (G)) (x, 0) (0, 1)).2 := hi.hasDerivAt.deriv
  have hn' : deriv X 0 ≠ 0 := hd₁.trans_ne hn
  have hh : AnalyticAt ℂ B (X 0) := hx'.symm ▸ ha
  refine ⟨(hh.comp hg).div hg.deriv hn',?_⟩
  change B (X 0) / deriv X 0 = _
  rw [hx',hb,hd,← hd₁,mul_div_cancel_right₀ _ hn']

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
