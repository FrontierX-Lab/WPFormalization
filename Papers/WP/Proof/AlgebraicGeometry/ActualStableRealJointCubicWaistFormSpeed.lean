import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinPull
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistFormRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistSpeedReal

/-! The exact real pairing, including the quadratic correction in the old chart. -/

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
local notation "D₃" => System.patch S k
local notation "H" => Patch.familyPoint (j := i) (x := x) (D₃) R₄ h₀ D₄ (atlas h₄) (atlas h₅)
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

local notation "Ω" => (2 * (π : ℂ) * Complex.I)

set_option maxHeartbeats 1300000 in
-- Elaborating the pulled-back velocity requires the full family chart and its derivative.
theorem spin_old_pairing (ht : (S.disk k).point 0 = (Y).prestable.marks 0)
    {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    {J : W × ℂ → Point T} {c : Point T → W × ℂ} {p : W × ℂ}
    (hc : H₄ J c p) (he : (G) (x, 0) = J p)
    {D a : ℂ} (hv : (fderiv ℂ (c ∘ (P₀)) x u).2 = spinRate D + D ^ 2 * a)
    (v : Model d₄) {Z : ℂ}
    (hz : Z = D * fibre_residue (spin_domain hr hx) S k v /
      deriv (spinOldRead hr hx S k c) 0) :
    4 * π * (spinChartResidue hr hx S k u v).im =
      -2 * ((Ω + D * a) * Ω * Z).re := by
  obtain ⟨_,hs⟩ := spin_speed_pull hr hx S k ht hu hc he
    (B := fun _ => spinRate D + D ^ 2 * a) analyticAt_const hv.symm
  change (spinRate D + D ^ 2 * a) / deriv (spinOldRead hr hx S k c) 0 =
    spinSpeed hr hx S k u at hs
  have h : (Ω + D * a) * Ω * Z = Ω * spinChartResidue hr hx S k u v := by
    rw [hz,spinChartResidue,ite_eq_left ht,← hs,spinRate]
    ring
  rw [h]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,
    Complex.ofReal_re,Complex.re_ofNat,Complex.im_ofNat]
  ring

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
