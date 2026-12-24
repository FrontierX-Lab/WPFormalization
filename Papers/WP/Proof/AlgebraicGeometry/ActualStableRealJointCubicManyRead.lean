import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManySplit

/-! Integrate both ends of one Stokes step at a fixed scale. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

open Collision (stable_succ)
open Surface Forget.Fibre Forget.Fibre.System Relative

namespace Drop.MeasuredCut

variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)
local notation "hr₁" => stable_succ hr
local notation "d₁" => WP.dimension g (n + 1)
local notation "V" => RealModel d₁
local notation "c₁" => complexify d₁
local notation "I₁" => Index (families hr₁)

local notation "P₁" => actualWPPeripheral g (n + 1) hr₁
local notation "D₁" => actualWPPants g (n + 1) hr₁
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₁" i:max z:max => Pieces.curve (domains hr₁) i (c₁ z)
attribute [local instance] finiteType
open Sparse
local notation "Y₀" => realDiagram (arrows hr)
local notation "J₀" => SmoothCurves.rotation d₁

open Physical.Weak Forget.Descent WP.External.TopPairing
local notation "S₀" => arrows hr
local notation "V₀" => cover hr
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Ω₁" i:max y:max => K.N.metrics.curvature 0 i y

local notation "W₂" => heightWeight (hr := hr)
variable (E : FixedClosed hr) (G : CrossWeight hr)

def manyRead (ε : ℝ) (p r : ℕ) (s : ℝ) (l : b₀) (y : V) :=
  G.value (i₀ l) y * (iteratedDeriv r (rise s) (K.moment (i₀ l) y) *
    K.manyDensity E ε p l y)

def manyMass (ε : ℝ) (p r : ℕ) (s : ℝ) :=
  ∑ l, ∫ y, K.manyRead E G ε p r s l y

theorem many_read_limit (H : Height hr₁)
    (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (ε : ℝ) (p r : ℕ) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4) :
    (∀ l, Integrable (K.manyRead E G ε p r s l)) ∧
    (∀ R l, Integrable fun y => (W₂) H R (i₀ l) y * K.manyRead E G ε p r s l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y * K.manyRead E G ε p r s l y)
      atTop (𝓝 (K.manyMass E G ε p r s)) := by
  have hi (l : b₀) : Integrable (K.manyDensity E ε p l) :=
    K.fold_integrable E.form (fixedCollision hr t ε).form hc
      (fun i => ((localized hr t ε).curvature.property.1 i).continuousOn.neg) l p
  have hh (l : b₀) := G.height_limit H l
    ((K.crossRise hs hu r).integrable_mul l (hi l)
      (fun y hy => by simp only [manyDensity,hy,zero_mul]))
    (fun y hy => by simp only [manyDensity,hy,zero_mul,mul_zero])
  exact ⟨fun l => (hh l).1,fun R l => (hh l).2.1 R,
    tendsto_finsetSum Finset.univ (fun l _ => (hh l).2.2)⟩

theorem many_eval (q : ℕ) (ε s : ℝ) (l : b₀) (y : V) :
    K.manyRead E G ε 0 (q+1) s l y +
      orderWeight q * K.manyRead E G ε (q+1) 0 s l y =
      K.manyBoundary E G ε q s l y := by
  dsimp only [manyRead,manyBoundary]
  rw [iteratedDeriv_zero]
  ring

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
