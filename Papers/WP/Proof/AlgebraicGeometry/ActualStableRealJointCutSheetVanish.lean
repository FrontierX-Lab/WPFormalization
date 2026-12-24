import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetAxes
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetDerivative

/-! Directional variation of all individual chart weights and their normalizing masses. -/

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


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy

local notation "L₀" => I₀ → ℝ

local notation "d₀" => WP.dimension g n
open Boundary

variable {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}
    {x : RealModel (WP.dimension g n)} {τ : RealModel (WP.dimension g n)}
local notation "J" => Outside.curves (P₀) p q

open SheetDerivative
variable (hm : Represented m x) (Ω : Alt (WP.dimension g n) 2) (hn : liouville Ω ≠ 0)
    (hc : AllRecharts h m x Ω)
    (w : Outside.curves (actualWPPeripheral g n h) p q) (hw : Outside.distance (m x) w.val ≤ 1 / 8)
    (hτ : ∀ v, Ω ![τ, v] = -(Outside.distance (m x) w.val *
      fderiv ℝ (fun y => Outside.distance (m y) w.val) x v))
include hm hn hc hw hτ

theorem sheetAxes_vanish (A : Phase h p q) (b : Sheet h A) (hz : b.val.1 (m x) ≠ 0) :
    Vanishes x τ (b.val.1 ∘ m) ∧ Vanishes x τ (b.val.2 ∘ m) := by
  obtain ⟨u,rfl⟩ := sheet_surjective h A b
  obtain ⟨hr,hp⟩ := (sheetTurn_plot_regular h (p := p) (q := q) hm).2 A u
  obtain ⟨hq,ht⟩ := sheet_axes h A u hm Ω hn hc w hw hτ hz
  exact ⟨⟨hr.differentiableAt one_ne_zero,hq⟩,⟨hp.differentiableAt one_ne_zero,ht⟩⟩

theorem sheetMassTerm_vanish (A : Phase h p q) (b : Sheet h A) :
    Vanishes x τ (sheetMassTerm h A b ∘ m) := by
  by_cases hz : b.val.1 (m x) = 0
  · have he : sheetMassTerm h A b (m x) = 0 := by rw [sheetMassTerm,hz,zero_mul]
    have hv : fderiv ℝ (sheetMassTerm h A b ∘ m) x = 0 :=
      IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y =>
        he.le.trans (sheetMassTerm_nonneg h A b (m y)))
    refine ⟨?_,by rw [hv]; rfl⟩
    obtain ⟨u,rfl⟩ := sheet_surjective h A b
    obtain ⟨hr,hp⟩ := (sheetTurn_plot_regular h (p := p) (q := q) hm).2 A u
    exact (hr.differentiableAt one_ne_zero).mul
      ((turnWindow_smooth.differentiable (by simp) _).comp x (hp.differentiableAt one_ne_zero))
  obtain ⟨hr,hp⟩ := sheetAxes_vanish h hm Ω hn hc w hw hτ A b hz
  exact hr.mul (hp.comp (turnWindow_smooth.differentiable (by simp) _))

theorem sheetMass_vanish (A : Phase h p q) : Vanishes x τ (sheetMass h A ∘ m) := by
  obtain ⟨T,hT⟩ := sheetMass_finite h A (m x)
  apply (Vanishes.sum (s := T) (sheetMassTerm_vanish h hm Ω hn hc w hw hτ A)).congr
  filter_upwards [hm.continuous.eventually hT] with y hy
  exact tsum_eq_sum hy

theorem sheetScale_vanish (A : sheetTurnCover h p q) (i : A.I) :
    Vanishes x τ (sheetTurnScale h A i ∘ m) := by
  have hh (j : A.I) := sheetMass_vanish h hm Ω hn hc w hw hτ (A.seed j)
  have hs (j : A.I) : Vanishes x τ (fun y => 1 - activate (sheetMass h (A.seed j) (m y))) :=
    (hh j).comp (F := fun t => 1 - activate t)
      ((differentiableAt_const _).sub (activate_smooth.differentiable (by simp) _))
  exact (Vanishes.prod (s := before A.key (A.key i)) hs).mul
    ((hh i).comp ((portion_smooth _).differentiableAt (by simp)))

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
