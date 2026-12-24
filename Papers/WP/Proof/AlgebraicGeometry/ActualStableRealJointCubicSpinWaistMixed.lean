import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistWedge

/-! Integrable majorants for mixed WP terms and the regular curvature contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)

open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "B₂" j:max i:max x:max => (K.N.metrics.curvature 0 + K.correctionForm j) i x


open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))

local notation "Vd" => Model d₀
local notation "N₁" => BorderedWP.Moduli (P₁) 0
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₂" i:max y:max => Pieces.curve (domains hr₁) i y
local notation "T₁" t:max => pairTurn hr₁ 0 (Fin.succ t)
open Cycles Function

local notation "Dom" i:max => LocalChart.domain (FramedChart.coordinates (source hr i))
local notation "c₂" => ContinuousLinearEquiv.symm c₁

open _root_.CategoryTheory
local notation "Qd" => source hr

variable {i j : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}


open Physical.Weak.Annuli
local notation "ρ₀" => Collision.Weight.squared (W₀ t) (sectionAt hr t)



local notation "H" l:max y:max => spinEnergy K.N (i₀ l) (K.coreRadius (i₀ l)) y
local notation "J" v:max => SmoothCurves.rotation d₀ v

theorem waist_energy_majorant (hN : GoodPotential hr₁ K.N) (l : b₀)
    (k : ℕ) (hk : k < d₀) {F B R : ℝ} (hF : 0 ≤ F) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    ∃ b : V → ℝ, Integrable b ∧ (∀ y, 0 ≤ b y) ∧
      ∀ y ∈ K.compactCore l ∩ smoothOpen hr₁ (i₀ l),
        let m := K.moment (i₀ l) y
        ∀ (T : Alt d₀ 2) (β : Alt d₀ 1) (ζ : V →L[ℝ] ℝ), 0 < m → ‖T‖ ≤ R →
          (∀ u, (m * ‖β ![u]‖) ^ 2 ≤ B * (H l y) u) →
          (∀ u, (ζ u) ^ 2 ≤ F * m ^ 6 * (H l y) u) →
          ‖bendCoeff (Ω₁ (i₀ l) y) T β ζ k‖ ≤ m ^ 2 * b y := by
  obtain ⟨b,hi,hb,hh⟩ := K.core_spin hN l (show 0 ≤ 1 + R + (F + B) by positivity)
  let c := ∑ j : Fin d₀, ‖probeWeight 1 k j‖
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨fun y => c * b y,hi.const_mul c,fun y => mul_nonneg hc (hb y),?_⟩
  intro y hy m T β ζ hm ht hβ hζ
  have he := energy_control hy.2 (hN.1 _ _ hy.2) (K.coreRadius (i₀ l))
  have hu (u : V) : ‖u‖ ^ 2 ≤ (H l y) u := (he.1 u).trans (le_max_left ..)
  have hnn := fun u => (sq_nonneg _).trans (hu u)
  have hq : Controlled (H l y) 1 (Ω₁ (i₀ l) y) := by
    intro u v
    exact (he.2.2 u v).trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_max_left ..) (le_max_left ..)) zero_le_one)
  refine waist_mixed_probe hm hβ hζ _ _ ?_ hk
  intro a₀ ha P hP
  refine hh y hy _ _ _ (hq.mono hnn (by linarith)) ?_ (hP.mono hnn (by linarith))
  refine ((Controlled.bounded hu ht).smul a₀).mono hnn ?_
  rw [Real.norm_of_nonneg ha.1]
  exact (mul_le_of_le_one_left hR ha.2).trans (by linarith)

theorem waist_mixed_majorant (hN : GoodPotential hr₁ K.N) (l : b₀)
    (k : ℕ) (hk : k < d₀) {F B R : ℝ} (hF : 0 ≤ F) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    ∃ b : V → ℝ, Integrable b ∧ (∀ y, 0 ≤ b y) ∧
      ∀ y ∈ K.compactCore l ∩ smoothOpen hr₁ (i₀ l),
        let m := K.moment (i₀ l) y
        ∀ (T : Alt d₀ 2) (β : Alt d₀ 1) (ζ : V →L[ℝ] ℝ), 0 < m → ‖T‖ ≤ R →
          (∀ u, (m * ‖β ![u]‖) ^ 2 ≤ B * (H l y) u) →
          (∀ u, (ζ u) ^ 2 ≤ F * m ^ 6 * (Ω₁ (i₀ l) y) ![u,J u]) →
          ‖bendCoeff (Ω₁ (i₀ l) y) T β ζ k‖ ≤ m ^ 2 * b y := by
  obtain ⟨b,hi,hb,hh⟩ := K.waist_energy_majorant hN l k hk hF hB hR
  refine ⟨b,hi,hb,?_⟩
  intro y hy m T β ζ hm ht hβ hζ
  refine hh y hy T β ζ hm ht hβ (fun u => (hζ u).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [K.N.curvature_apply (i₀ l) hy.2]
  exact (mass_axis hy.2 (hN.1 _ _ hy.2) (Annuli.normal (K.coreRadius (i₀ l)) y) u).2.2.2.trans
    (le_max_left ..)

theorem waist_slot_majorant (hN : GoodPotential hr₁ K.N) (l : b₀)
    {B : ℝ} (hB : 0 ≤ B) (C : ℝ) :
    ∃ b : V → ℝ, Integrable b ∧ (∀ y, 0 ≤ b y) ∧
      ∀ y ∈ K.compactCore l ∩ smoothOpen hr₁ (i₀ l),
        let m := K.moment (i₀ l) y
        ∀ (β : Alt d₀ 1) (ζ : V →L[ℝ] ℝ), 0 < m →
          (∀ u, (m * ‖β ![u]‖) ^ 2 ≤ B * (H l y) u) → ‖ζ‖ ≤ C * m ^ 3 →
          ‖flux (Ω₁ (i₀ l) y) 0 β ζ‖ ≤ m ^ 2 * b y := by
  have hd : 0 < d₀ := by
    have hs := K.stable
    unfold WP.dimension
    omega
  obtain ⟨b,hi,hb,hh⟩ := K.waist_energy_majorant hN l 0 hd (sq_nonneg C) hB (le_refl 0)
  refine ⟨b,hi,hb,?_⟩
  intro y hy m β ζ hm hβ hζ
  rw [← bendCoeff_zero _ 0]
  refine hh y hy 0 β ζ hm (by simp) hβ ?_
  intro u
  have hu := ((energy_control hy.2 (hN.1 _ _ hy.2) (K.coreRadius (i₀ l))).1 u)
  have hv := (ζ.le_opNorm u).trans (mul_le_mul_of_nonneg_right hζ (norm_nonneg _))
  rw [← sq_abs,← Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans ?_
  rw [mul_pow,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left (hu.trans (le_max_left ..)) (by positivity)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
