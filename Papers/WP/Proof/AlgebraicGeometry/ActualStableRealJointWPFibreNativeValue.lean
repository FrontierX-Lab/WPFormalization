import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreNativeDensity

/-! Agreement of the complete raw hyperbolic potential with the genuine interior Deligne norm. -/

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
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville

open Surface
variable (U : UniformizesCurves hr)

theorem native_ae (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z)
    (hx : x ∈ smoothOpen hr i) (S : Sys) (k : Fin S.size) :
    interiorDensity μ N hx S k =ᵐ[volume] rawDensity μ U hx S k := by
  have hn : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using (measure_singleton (μ := volume) (0 : ℂ))
  exact hn.mono fun _ h => native_agrees μ N U hN hx S k h

theorem native_integrable (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z)
    (hx : x ∈ smoothOpen hr i) (S : Sys) (k : Fin S.size) :
    Integrable (interiorDensity μ N hx S k) :=
  (raw_integrable μ U hx S k).congr (native_ae μ N U hN hx S k).symm

theorem native_value (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z) :
    interiorValue μ N hW = rawValue μ U hW := by
  funext j y
  by_cases hx : y ∈ smoothOpen hr j
  · let _ := hx.2
    obtain ⟨S⟩ := disk_system hr ((domains hr).curve j (c₀ y))
    have hh : (∑ k, ∫ z, interiorDensity μ N hx S k z) = ∑ k, ∫ z, rawDensity μ U hx S k z :=
      Finset.sum_congr rfl fun k _ => integral_congr_ae (native_ae μ N U hN hx S k)
    rw [interior_formula μ N hW hx S (native_integrable μ N U hN hx S),
      raw_formula μ U hW hx S (raw_integrable μ U hx S), hh]
  rw [interiorValue, rawValue, dite_eq_right (fun h => hx h.choose),
    dite_eq_right (fun h => hx h.choose)]

theorem hyperbolic_value
    (hs : ∀ i, ContDiffOn ℝ ∞ (hyperbolicSquare hr U i) (valid hr₁ i)) :
    interiorValue μ (hyperbolicMetric hr U hs) hW = rawValue μ U hW :=
  native_value μ _ hW U (fun _ _ _ => rfl)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
