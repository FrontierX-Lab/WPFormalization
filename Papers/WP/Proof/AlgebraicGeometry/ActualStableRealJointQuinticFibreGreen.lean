import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFibreIntegral

/-! Green reduction of the cubic fibre density using decomposability of the Beltrami trace. -/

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
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {hr}
local notation "h₄" => hr
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedMetric h₄)
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g n
local notation "d₅" => WP.dimension g (n + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families hr)}
    {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

section
local notation "K" => prodJ (Hermitian.J d₄)

local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k


open Puncture

open Plane

/-- Only vertical derivatives enter the energy. -/
def diskEnergy (r : ℝ) (f g : ℂ → ℝ) (z : ℂ) :=
  -Plane.dot f g z / 2 - π ^ 2 * dd f z * dd g z / r

section Local

variable {f g : ℂ → ℝ}

private theorem local_product (hf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y)
    (hg : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ g y) :
    dd (f * g) z = dd f z * g z + f z * dd g z +
      (-(4 * π)⁻¹ * 2) * Plane.dot f g z := by
  obtain ⟨p,hp,_,h₁⟩ := Relative.local_extension (isCompact_singleton (x := z)) f
    (by simpa using hf)
  obtain ⟨q,hq,_,h₂⟩ := Relative.local_extension (isCompact_singleton (x := z)) g
    (by simpa using hg)
  have he := h₁ z (mem_singleton z)
  have hu := h₂ z (mem_singleton z)
  have h := product_dd (z := z) hp hq
  change dd (p * q) z = dd p z * q z + p z * dd q z + _ * Plane.dot p q z at h
  rw [dd,Relative.congr _ (he.mul hu),dd,Relative.congr _ he,dd,Relative.congr _ hu,
    he.self_of_nhds,hu.self_of_nhds,Plane.dot_congr he hu] at h
  exact h

private theorem product_energy (hf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y)
    (hg : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ g y) {r a b : ℝ} (hr : 0 < r)
    (ha : 4 * π * dd f z = -4 * r * f z - a)
    (hb : 4 * π * dd g z = -4 * r * g z - b) :
    r * (f z * g z) =
      a * b / (16 * r) + diskEnergy r f g z - π * dd (f * g) z := by
  have he : a = -4 * r * f z - 4 * π * dd f z := by linarith
  have hu : b = -4 * r * g z - 4 * π * dd g z := by linarith
  rw [he,hu,diskEnergy,local_product hf hg]
  field_simp
  ring

private theorem trace_decomposable (p : ℝ) (a b c d : ℂ) :
    traceWedge (Liouville.beta p a) (Liouville.beta p b) *
      traceWedge (Liouville.beta p c) (Liouville.beta p d) -
      traceWedge (Liouville.beta p a) (Liouville.beta p c) *
      traceWedge (Liouville.beta p b) (Liouville.beta p d) +
      traceWedge (Liouville.beta p a) (Liouville.beta p d) *
      traceWedge (Liouville.beta p b) (Liouville.beta p c) = 0 := by
  simp only [trace_beta,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

end Local

local notation "F₄" a:max b:max => Relative.restrict x (residual J₄ φ₄ a b)
local notation "V₄" y:max => Real.exp (φ₄ (x,y))
local notation "T₄" a:max b:max y:max =>
  traceWedge (deformation J₄ φ₄ a (x,y)) (deformation J₄ φ₄ b (x,y))
local notation "wt₅" => S.weight k k

def energyDensity (u v w t : Model d₄) (z : ℂ) :=
  (wt₅) z * (diskEnergy (V₄ z) (F₄ u v) (F₄ w t) z -
    diskEnergy (V₄ z) (F₄ u w) (F₄ v t) z + diskEnergy (V₄ z) (F₄ u t) (F₄ v w) z)

def greenTerm (u v w t : Model d₄) (z : ℂ) :=
  (wt₅) z * dd ((F₄ u v) * (F₄ w t)) z

private theorem trace_pfaffian (u v w t : Model d₄) (z : ℂ) :
    T₄ u v z * T₄ w t z - T₄ u w z * T₄ v t z + T₄ u t z * T₄ v w z = 0 :=
  trace_decomposable _ _ _ _ _

set_option maxHeartbeats 1700000 in
-- Green's formula on three pairs of coefficients of the horizontal curvature.
theorem energy_point (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (u v w t : Model d₄) :
    diskDensity hx S k u v w t z =
      energyDensity hx S k u v w t z - π *
        (greenTerm hx S k u v w t z - greenTerm hx S k u w v t z + greenTerm hx S k u t v w z) := by
  have hs (a b) := (fibre_smooth_residual hx S k hz ho a b).mono fun _ h => h.1
  have hh (a b c d : Model d₄) := product_energy (hs a b) (hs c d)
    (Real.exp_pos _) (fibre_mass_formula hx S k hz ho a b) (fibre_mass_formula hx S k hz ho c d)
  change (wt₅) z * (V₄ z * ((F₄ u v) z * (F₄ w t) z -
    (F₄ u w) z * (F₄ v t) z + (F₄ u t) z * (F₄ v w) z)) = _
  rw [mul_add,mul_sub,hh,hh,hh]
  unfold energyDensity greenTerm
  linear_combination ((wt₅) z / (16 * (V₄ z))) * trace_pfaffian hx S k u v w t z

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
