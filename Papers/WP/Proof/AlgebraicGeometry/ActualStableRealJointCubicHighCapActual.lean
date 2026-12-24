import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighCapPair
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighCapDouble

/-! Actual compact curvature moments for two disjoint pairs with independent scales. -/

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


open Function Sweep WP.Analysis.DifferentialPolynomials

theorem actual_limit {U : Type*} {l : Filter U} {s : U → Fin 2 → ℝ}
    (N : Scalar h₂ 0) (H : Height h₂) (h : BoundedChart h₁ N H) (e : Fin 2 ↪ Fin n)
    (k : Fin 2 → ℕ) (hs : ∀ i, Tendsto (fun u => s u i) l (𝓝[>] 0)) (ε δ : ℝ) :
    Tendsto (fun u => boxMoment (boundaryValue g n) e k (s u)) l
      (𝓝 ((orderWeight (k 0) * orderWeight (k 1)) *
        ∑ b, ∫ y, mass hr (k 0) (k 1) N (e 1) (e 0) ε δ b y)) := by
  have he : e 1 ≠ e 0 := e.injective.ne (by decide)
  rw [(double_read hr _ _ N H h he ε δ).2]
  have hd : WP.dimension g n + 1 ≤ d₂ := by
    rw [Collision.dimension_succ h₁,Collision.dimension_succ hr]
    exact Nat.le_succ _
  exact pair_limit e k hd hs

def axes {t u : Fin n} (htu : t ≠ u) : Fin 2 ↪ Fin n where
  toFun := ![u,t]
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (htu hij.symm).elim
    · exact (htu hij).elim
    rfl

theorem actual_two_scales {t u : Fin n} (htu : t ≠ u) {a : ℝ}
    (L : MeasuredCut h₁ t.succ a) (p q : ℕ) (ε δ : ℝ) :
    Tendsto (fun s => boxMoment (boundaryValue g n) (axes htu) ![p,q] ![s,s ^ 2])
      (𝓝[>] 0) (𝓝 ((orderWeight p * orderWeight q) *
        ∑ b, ∫ y, (ω₂ b) y * fixedVolume (L.N.metrics.curvature 0 (i₂ b) y)
          (((SW) (-cotangentForm (localized h₁ u.succ ε))).val.val (i₂ b) y)
          (-(localized h₁ t.succ δ).curvature.val (i₂ b) y) (p + 1) (q + 1))) := by
  have hs (i : Fin 2) : Tendsto (fun s : ℝ => ![s,s ^ 2] i) (𝓝[>] 0) (𝓝[>] 0) := by
    fin_cases i
    · exact tendsto_id
    change Tendsto (fun s : ℝ => s ^ 2) _ _
    refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
    · simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_right nhdsWithin_le_nhds).pow 2)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_pos (show (0 : ℝ) < x from hx) _
  rw [map_neg]
  exact actual_limit hr L.N L.height L.bound (axes htu) ![p,q] hs ε δ

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.HighCap
