import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickSamples

/-! A smooth fibre of the separating map in actual surface coordinates. -/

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


local notation "Q" => source hr


open WP.Geometry.Prestable WP.Geometry.SectionConormal Tail
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
variable {h : 2 < 2 * 0 + n} (V₀ : UniformizesCurves h)
    (C : StableMarkedCurveFamily k₀ 0 3) [Smooth C.prestable.projection]
    (s : unit k₀ ≅ markedCotangent C 0) (M : SourceMetric h)

local notation "Q₀" => source h
local notation "I₀" => Index (families (stable_succ h))
local notation "d₊" => WP.dimension 0 (n + 1)

open Sphere Metric WP.Geometry.ComponentStability
open scoped Manifold

variable (R : StableMarkedCurveFamily k₀ 0 n) [Smooth R.prestable.projection]


open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
local notation "U₃" => genusZero_uniformizes h₃
local notation "Δ₀" => linearGroup (markedImage (Classical.choose ((U₃) C)))
local notation "J₃" => develop h₃ (U₃) C
local notation "L₀" => loc h₃ C false

open Clutch.Contract
variable (A : Family 0 n) (x : Point A.base)

local notation "R₁₀" => cartesianStableFamily (StableMarkedFamilyOver.family A) x
local notation "ρ" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family A))
local notation "m₀" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family A))


theorem trinion_images (h : 2 < 2 * 0 + n) (hx : x ≫ A.ground = 𝟙 _)
    [Smooth (cartesianStableFamily A.family x).prestable.projection]
    (q : A.family.prestable.curve ⟶ C.prestable.curve)
    (hq : q ≫ C.prestable.projection = (ρ) ≫ A.ground)
    (hi : IsIso (pullback.fst (ρ) x ≫ q))
    (a : Fin n → Surface h₃ C) (ha : ∀ i, (a i).point = x ≫ (m₀) i ≫ q) :
    ∃ J : Surface h (R₁₀) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface h₃ C,
      (∀ i, J (Surface.marked h i) = a i) ∧
        ∀ y, (J y).point = y.point ≫ pullback.fst (ρ) x ≫ q := by
  let u : (R₁₀).prestable.curve ≅ C.prestable.curve := asIso (pullback.fst (ρ) x ≫ q)
  have hp : u.hom ≫ C.prestable.projection = (R₁₀).prestable.projection := by
    unfold u
    rw [asIso_hom,Category.assoc,hq,← Category.assoc,
      pullback.condition,Category.assoc,hx,Category.comp_id]
    rfl
  obtain ⟨J,hJ⟩ := analytic_trinion h (R₁₀) C u hp
  refine ⟨J,fun i => ?_,hJ⟩
  apply Surface.ext
  rw [hJ,ha]
  change (R₁₀).prestable.marks i ≫ pullback.fst (ρ) x ≫ q = _
  have ht : (R₁₀).prestable.marks i ≫ pullback.fst (ρ) x = x ≫ (m₀) i :=
    cartesianMarks_fst _ _ _ A.family.prestable.section_eq i
  rw [← Category.assoc,ht,Category.assoc]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
