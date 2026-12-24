import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinContour

/-! Express the relative speed in a coordinate of the actual stabilized fibre. -/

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
def spinPosition (a : Model d₄) : Point T := ((F₄) i).point a ≫ (F₄).position i

def spinImage : Model d₄ × ℂ → Point T :=
  let f : Model d₄ × ℂ → Point ((domains h₄).family i).family.prestable.curve := H
  (F₄).image i f

local notation "G" => spinImage hr hx S k

set_option maxHeartbeats 900000 in
-- Compare the narrowed source and original total-space charts at the retained point.
theorem spin_speed_chart (ht : (S.disk k).point 0 = (Y).prestable.marks 0)
    {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    {J : W × ℂ → Point T} {c : Point T → W × ℂ} {p : W × ℂ}
    (hc : H₄ J c p) (he : (G) (x, 0) = J p) :
    let X := c ∘ spinImage hr hx S k
    let P := c ∘ spinPosition hr (i := i)
    AnalyticAt ℂ X (x, (0 : ℂ)) ∧ (fderiv ℂ X (x, 0) (0, 1)).2 ≠ 0 ∧
      (fderiv ℂ P x u).2 = spinSpeed hr hx S k u * (fderiv ℂ X (x, 0) (0, 1)).2 := by
  obtain ⟨σ,ha,hz,hσ,_⟩ := leaf_section h₀ S k 0 ht
  have hz' : (0 : ℂ) ∈ ball (0 : ℂ) (S.disk k).small.r := mem_ball_self (S.disk k).small.pos
  have ht' := (genuine h₀ S k hz').self_of_nhds
  obtain ⟨_,hn,hv⟩ := fibreMotion_zero hr hx hu ht' ha hz hσ hc he
  have hf := ((F₄).image_germ i (narrowed_germ hr hx ht') hc he).1
  intro X P
  refine ⟨hf,hn,?_⟩
  rw [spinSpeed,(spin_section_germ hr hx S k ha hz hσ).fderiv_eq]
  exact hv

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
