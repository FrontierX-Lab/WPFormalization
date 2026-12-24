import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFibreMean

/-! A centred cubic fibre formula separating the measured Weil–Petersson square. -/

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
local notation "R₅" b:max c:max => Relative.restrict x (residual J₄ φ₄ b c)
local notation "tr₅" b:max c:max z:max =>
  traceWedge (deformation J₄ φ₄ b (x, z)) (deformation J₄ φ₄ c (x, z))
local notation "wt₅" => S.weight k k



section
variable {m : ℕ} {a b : Fin m → ℂ → ℝ} {p q : ℝ}

private def Totals (f : Fin m → ℂ → ℝ) (r : ℝ) :=
  (∀ k, Integrable (f k)) ∧ (∑ k, ∫ z, f k z) = r

private theorem Totals.add (ha : Totals a p) (hb : Totals b q) :
    Totals (fun k z => a k z + b k z) (p + q) := by
  refine ⟨fun k => (ha.1 k).add (hb.1 k),?_⟩
  simp_rw [integral_add (ha.1 _) (hb.1 _)]
  rw [Finset.sum_add_distrib,ha.2,hb.2]

private theorem Totals.sub (ha : Totals a p) (hb : Totals b q) :
    Totals (fun k z => a k z - b k z) (p - q) := by
  refine ⟨fun k => (ha.1 k).sub (hb.1 k),?_⟩
  simp_rw [integral_sub (ha.1 _) (hb.1 _)]
  rw [Finset.sum_sub_distrib,ha.2,hb.2]

private theorem Totals.mul (ha : Totals a p) (c : ℝ) :
    Totals (fun k z => a k z * c) (p * c) := by
  refine ⟨fun k => (ha.1 k).mul_const c,?_⟩
  simp_rw [integral_mul_const]
  rw [← Finset.sum_mul,ha.2]

private theorem Totals.congr (ha : Totals a p) (he : ∀ k z, a k z = b k z) (hp : p = q) :
    Totals b q := by
  rw [← funext (fun k => funext (he k)),← hp]
  exact ha

end

def fibreMean (u v : Model d₄) : ℝ := -nativeTrace hx S u v / (4 * fibreVolume g n)

def diskCentred (u v : Model d₄) (z : ℂ) :=
  diskMass hx S k z * ((R₅ u v) z - fibreMean hx S u v)

def diskCovariance (u v w t : Model d₄) (z : ℂ) :=
  diskMass hx S k z * pfFour
    (fun a b => (R₅ a b) z - fibreMean hx S a b) u v w t

private theorem mean_totals (u v : Model d₄) :
    Totals (fun k => diskCentred hx S k u v) 0 := by
  have ha : Totals (fun k => diskLinear hx S k u v) (-nativeTrace hx S u v / 4) :=
    ⟨fun k => disk_linear_integrable hx S k u v,disk_linear_sum hx S u v⟩
  have hb : Totals (fun k => diskMass hx S k) (fibreVolume g n) :=
    ⟨fun k => disk_mass_integrable hx S k,disk_mass_sum hx S⟩
  refine (ha.sub (hb.mul (fibreMean hx S u v))).congr ?_ ?_
  · intro j z
    rw [diskLinear,diskCentred,mul_sub]
  have hp := fibreVolume_pos hr
  rw [fibreMean]
  field_simp
  ring

theorem centred_integral (u v : Model d₄) :
    (∑ j, ∫ z, diskCentred hx S j u v z) = 0 := (mean_totals hx S u v).2

variable (hn : n = 0)
include hn

set_option maxHeartbeats 1300000 in
-- Expansion of the six pairings of mean and centred coefficients.
private theorem covariance_totals (u v w t : Model d₄) :
    Totals (fun k => diskCovariance hx S k u v w t)
      ((∑ k, ∫ z, diskDensity hx S k u v w t z) -
       pfFour (nativeTrace hx S) u v w t / (16 * fibreVolume g n)) := by
  have ha : Totals (fun k => diskDensity hx S k u v w t)
      (∑ k, ∫ z, diskDensity hx S k u v w t z) :=
    ⟨fun k => integrable_disk_density hx S k hn u v w t,rfl⟩
  have hb : Totals (fun k => diskMass hx S k) (fibreVolume g n) :=
    ⟨fun k => disk_mass_integrable hx S k,disk_mass_sum hx S⟩
  have ht (a b c d : Model d₄) :=
    ((mean_totals hx S a b).mul (fibreMean hx S c d)).add
      ((mean_totals hx S c d).mul (fibreMean hx S a b))
  have hc := ((ht u v w t).sub (ht u w v t)).add (ht u t v w)
  refine ((ha.sub (hb.mul (pfFour (fibreMean hx S) u v w t))).sub hc).congr ?_ ?_
  · intro j z
    simp only [diskCentred,diskCovariance,diskDensity,diskMass,pfFour,Relative.restrict]
    ring
  simp only [zero_mul,add_zero,sub_zero]
  congr 1
  have hp := fibreVolume_pos hr
  unfold pfFour fibreMean
  field_simp
  ring

theorem covariance_integral (u v w t : Model d₄) :
    (∀ k, Integrable (diskCovariance hx S k u v w t)) ∧
      (∑ k, ∫ z, diskDensity hx S k u v w t z) =
        pfFour (nativeTrace hx S) u v w t / (16 * fibreVolume g n) +
        ∑ k, ∫ z, diskCovariance hx S k u v w t z := by
  obtain ⟨hi,he⟩ := covariance_totals hx S hn u v w t
  exact ⟨hi,by rw [he]; ring⟩

theorem hyperbolic_covariance :
    ∀ᶠ j in atTop, ∀ u v w t : Model d₄,
      π ^ 3 * (∑ k, ∫ z : ℂ, diskCube hx S k (approximation N₄ j) u v w t z) =
        6 * (pfFour (nativeTrace hx S) u v w t / (16 * fibreVolume g n) +
          ∑ k, ∫ z, diskCovariance hx S k u v w t z) := by
  filter_upwards [hyperbolic_fibre hx S hn] with j hj u v w t
  rw [← (covariance_integral hx S hn u v w t).2]
  exact (hj u v w t).2

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
