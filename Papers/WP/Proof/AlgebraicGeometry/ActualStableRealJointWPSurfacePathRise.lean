import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathCompare
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreBranches

/-! The marked fibre motions lift simultaneously to the unit disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set IsManifold
open scoped Manifold ContDiff Topology UpperHalfPlane MatrixGroups
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.CuspDiskFamily
open Collision (stable_succ dimension_succ)

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₊" => stable_succ hr
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "P₁" => actualWPPeripheral g n hr
local notation "SL₂" => SL(2, ℝ)

variable {j : Index (families (stable_succ hr))} {x : Model (WP.dimension g (n + 1))}
  (hx : x ∈ (domains (stable_succ hr) j).coordinates.domain)
  [Smooth ((domains (stable_succ hr)).curve j x).prestable.projection]
  (S : System (Drop.forget (stable_succ hr)) ((domains (stable_succ hr)).curve j x))
  (i k : Fin S.size) {z v : ℂ}
local notation "Y" => Pieces.curve (domains (stable_succ hr)) j x
local notation "X" => Surface (stable_succ hr) Y
local notation "V" => Model (WP.dimension g (n + 1))
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains (stable_succ hr)) j)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "place" => Point X₀
local notation "coords" => FramedChart.coordinates (domains (stable_succ hr) j)
local notation "π₀" => pullback.fst pr (LocalChart.point coords x)
local notation "p" i:max => parametrization (stable_succ hr) (S.disk i)
local notation "r" i:max => Disk.r (Disk.small (System.disk S i))
local notation "H" i:max => Patch.familyPoint (S.patch i) (comparisons (stable_succ hr)) hx
  (dimension_succ (stable_succ hr)) (atlas (stable_succ hr)) (atlas (stable_succ (stable_succ hr)))
local notation "Q" i:max => Patch.recover (S.patch i) (comparisons (stable_succ hr)) hx
  (dimension_succ (stable_succ hr)) (atlas (stable_succ hr)) (atlas (stable_succ (stable_succ hr)))
local notation "core" => (V × ℂ) × Model S.size
local notation "germ" => System.FamilyGerm (P := domains (stable_succ hr)) (j := j)

variable (I : Finset (Fin S.size)) (a : Fin S.size → Model (WP.dimension g (n + 1)) → ℂ)
local notation "F₀" => (V → X → place)

local notation "s₀" => sample S i
local notation "u₀" => Travels hx S Finset.univ

local notation "Z" y:max => Pieces.curve (domains (stable_succ hr)) j y
local notation "Y₁" y:max => Surface (stable_succ hr) (Z y)
local notation "A" y:max => above (hr := (stable_succ hr)) (j := j) (x := y)

local notation "G₀" y:max => sheet hr (Z y)

open Physical.SmoothCurves

def Disks (G : F₀) (L : V → ℂ → ℂ) : Prop :=
  ∀ᶠ y in 𝓝 x, L y 0 = 0 ∧ (∃ u : ↥𝔻₀ ≃ₜ ↥𝔻₀, ∀ w : ↥𝔻₀, L y w = (u w).val) ∧
    ∃ (_ : Smooth (Z y).prestable.projection), y ∈ (coords).domain ∧
      ∀ z, G y ((G₀ x) z) = (A y) ((G₀ y) (L y z))

theorem rise (hv : x ∈ valid h₊ j) :
    ∃ (G : F₀) (a : Fin S.size → V → ℂ) (L : V → ℂ → ℂ),
      u₀ G ∧ Marks hx S Finset.univ a G ∧ Disks hr G L ∧
      (∀ i, AnalyticAt ℂ (a i) x ∧ a i x = 0 ∧
        ∀ l, (S.disk i).point 0 = (Y).prestable.marks l →
          ∀ᶠ y in 𝓝 x, (H i) (y, a i y) = (coords).point y ≫ (base).prestable.marks l) := by
  obtain ⟨G,a,hG,hM,ha,hf⟩ := family hx S
  have h : ∀ᶠ y in 𝓝 x, ∃ L : ℂ → ℂ,
      L 0 = 0 ∧ (∃ u : ↥𝔻₀ ≃ₜ ↥𝔻₀, ∀ w : ↥𝔻₀, L w = (u w).val) ∧
      ∃ (_ : Smooth (Z y).prestable.projection), y ∈ (coords).domain ∧
        ∀ z, G y ((G₀ x) z) = (A y) ((G₀ y) (L z)) := by
    filter_upwards [hf,(valid_open h₊ _).eventually_mem hv,
      (coords).isOpen.eventually_mem hx] with y hy hv' hy'
    have hs := hv'.2
    rw [ContinuousLinearEquiv.apply_symm_apply] at hs
    obtain ⟨J,hJ,hJ'⟩ := hy
    obtain ⟨L,hL,hu,he⟩ := sheet_lift hr Y (Z y) J hJ'
    exact ⟨L,hL,hu,hs,hy',fun z => by rw [he,hJ]⟩
  classical
  let L := fun y => if hy : ∃ B : ℂ → ℂ,
      B 0 = 0 ∧ (∃ u : ↥𝔻₀ ≃ₜ ↥𝔻₀, ∀ w : ↥𝔻₀, B w = (u w).val) ∧
      ∃ (_ : Smooth (Z y).prestable.projection), y ∈ (coords).domain ∧
        ∀ z, G y ((G₀ x) z) = (A y) ((G₀ y) (B z)) then hy.choose else 0
  refine ⟨G,a,L,hG,hM,?_,ha⟩
  filter_upwards [h] with y hy
  unfold L
  rw [dite_eq_left hy]
  exact hy.choose_spec

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
