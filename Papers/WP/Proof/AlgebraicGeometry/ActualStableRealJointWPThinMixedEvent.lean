import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedCount

/-! Replace each weighted orbit integral with a genuine moment event. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN
open scoped ENNReal

namespace Sweep

open Physical.Surgery

variable (hg : 3 ≤ g) (T : List ℝ) (hT : Nonneg T)
local notation "S₀" => source hg T hT
local notation "j₀" => Fin.succ (0 : Fin (List.length T + 1))

def event (R : ℝ) : Set (S₀).Q := {q | pairMoment 0 j₀ q < R ^ 2 / 2}

def observed (q : (S₀).Q) := Real.sqrt (2 * pairMoment 0 j₀ q)

theorem event_measurable (R : ℝ) : MeasurableSet (event hg T hT R) :=
  measurableSet_lt (measurable_pairMoment _ _) measurable_const

theorem orbital_event {R : ℝ} (hR : 0 < R) (hl : R ≤ 1 / 2) (hb : R ≤ ShortExit.bound)
    (u : ℝ → ℝ≥0∞) : orbital hg T hT ((Ioo 0 R).indicator u) =
      ∫⁻ q in event hg T hT R, u (observed hg T hT q) ∂(S₀).ν := by
  have h : Ends (S₀) 0 j₀ (code hg T hT) := (exists_code hg T hT).choose_spec
  have hr : 2 < 2 * g + (T.length + 1) := by omega
  rw [← lintegral_indicator (event_measurable hg T hT R)]
  apply lintegral_congr
  intro q
  have H := Mixed.weighted hr (S₀).hp (t := 0) rfl rfl h hR hl hb u
     ((S₀).section_exists.choose q)
  have hq := (S₀).section_exists.choose_spec.2 q
  change _ = (event hg T hT R).indicator (fun y => u (observed hg T hT y))
    ((S₀).proj ((S₀).section_exists.choose q)) at H
  rw [hq] at H
  exact H

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
