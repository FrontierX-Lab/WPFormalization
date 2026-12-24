import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapPhysical
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighCapVolume

/-! Read both independent collision orders on the full physical chart cover. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.HighCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

open JointCap Drop
open Collision (stable_succ)
attribute [local instance] finiteType
variable (hr : 2 < 2 * g + n)

local notation "h₁" => stable_succ hr
local notation "h₂" => stable_succ h₁
local notation "d₁" => WP.dimension g (n + 1)
local notation "d₂" => WP.dimension g (n + 2)
local notation "J₁" => Index (families h₁)
local notation "J₂" => Index (families h₂)
local notation "V₁" => RealModel d₁
local notation "V₂" => RealModel d₂
local notation "c₁" => complexify d₁
local notation "c₂" => complexify d₂
local notation "Q₁" => source hr
local notation "Q₂" => source h₁
local notation "Y₁" => realDiagram (arrows hr)
local notation "Y₂" => realDiagram (arrows h₁)
local notation "F" => Drop.forget h₁

open Transfer Forget.Descent Physical OpenSmoothChartArrows WP.External WP.External.TopPairing

local notation "SW" => movedClosed (arrows h₁) (atlas h₂) h₂ (swapFresh n) 2
local notation "M₁" => MarkedMap.map (markedProjection h₁)
local notation "T₁" => promote (inside hr)

open MeasureTheory
local notation "b₂" => Fin (Drop.finite h₁).choose
local notation "R₂" => arrows h₁
local notation "U₂" => cover h₁
local notation "i₂" l:max => ((U₂).piece l).target
local notation "ω₂" l:max => ((U₂).normalized R₂ l).realWeight
local notation "IC" => OpenSmoothChartArrows.integrateEven (Y₂) d₂
  (FiniteCover.pair (arrows h₁) (cover h₁))

open Physical.SmoothCurves Physical.Boundary Physical.Weak

def mass (p q : ℕ) (N : Scalar h₂ 0) (t u : Fin n) (ε δ : ℝ) (l : b₂) (x : V₂) :=
  (ω₂ l) x * fixedVolume (N.metrics.curvature 0 (i₂ l) x)
    (-(exchanged hr u ε).val.val (i₂ l) x)
    (-(localized h₁ t.succ δ).curvature.val (i₂ l) x) (p+1) (q+1)

theorem corner_dual (p q : ℕ) (N : Scalar h₂ 0) (t u : Fin n) (ε δ : ℝ) (l : b₂) (x : V₂) :
    dual d₂ p q (fun i j => corner hr N t u ε δ (radius j) (radius i) l x) =
      mass hr p q N t u ε δ l x := by
  unfold corner JointCap.sample JointCap.shift
  simp only [radius_sq,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_div]
  exact weighted_volume p q ((ω₂ l) x) (N.metrics.curvature 0 (i₂ l) x)
    (-(exchanged hr u ε).val.val (i₂ l) x) (-(localized h₁ t.succ δ).curvature.val (i₂ l) x)

open Sweep WP.Analysis.DifferentialPolynomials

theorem double_read (p q : ℕ) (N : Scalar h₂ 0) (H : Height h₂) (h : BoundedChart h₁ N H)
    {t u : Fin n} (htu : t ≠ u) (ε δ : ℝ) :
    (∀ l, Integrable (mass hr p q N t u ε δ l)) ∧
    (∑ l, ∫ x, mass hr p q N t u ε δ l x) =
      dual d₂ p q (fun i j =>
        boxIntegral (boundaryValue g n) [(t,radius j),(u,radius i)] 0) := by
  let M := fun i j : Fin (d₂ + 1) => corner hr N t u ε δ (radius j) (radius i)
  have hp (i j : Fin (d₂ + 1)) := physical_box hr N H h htu ε δ (radius j) (radius i)
  have he (l : b₂) : mass hr p q N t u ε δ l = fun x =>
      ∑ i, ∑ j, fixedWeight (p+1) i * fixedWeight (q+1) j * M i j l x :=
    funext fun x => (corner_dual hr p q N t u ε δ l x).symm
  have ha := double_average (fun i j : Fin (d₂ + 1) => fixedWeight (p+1) i *
    fixedWeight (q+1) j)
    M (fun i j => (hp i j).1)
  simp_rw [he]
  refine ⟨ha.1,ha.2.trans ?_⟩
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (_ * ·) (hp i j).2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.HighCap
