import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualSingleCuspTerminalPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualPositiveCuspFrames
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSeparatedCutReturn
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Align the original smooth peripheral contour with the positive written
deck of its actual cusp, recording its original parameter direction. -/

noncomputable section
set_option autoImplicit false
open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ
local notation "X" => Space Γ C

include hz in
/-- Use the positive per-class deck while keeping the original parameter
readout through a recorded reversal. -/
theorem exists_actual_original_positive_aligned_cusp_lift
    (f : ClosedLoop X) (hSimple : f.Simple) (hSmooth : smoothClosedLoop Γ C f)
    (hInside : f.trace ⊆ relativeInterior Γ C)
    (hNonNull : basedClass (closedPieceLoopInOrbit f) ≠ 1)
    (hZero : ¬ (closedPieceLoopInOrbit f).PositiveHomotopyLength) :
    ∃ (c : ParabolicCuspClass Γ) (q : ℝ → ℍ) (reverse : Bool),
      ContDiff ℝ ∞ (fun t => (q t : ℂ)) ∧
      (∀ t, deriv (fun t => (q t : ℂ)) t ≠ 0) ∧
      InjOn (π ∘ q) (Ico (0 : ℝ) 1) ∧
      (∀ t, q (t + 1) = positiveCuspDeck Γ c • q t) ∧
      (∀ t : unitInterval, π (q (if reverse then -t.val else t.val)) = (f.map t).val) ∧
      (∀ t, π (q t) ∈ interior (imageDomain Γ C)) ∧
      range (π ∘ q) = (closedPieceLoopInOrbit f).trace := by
  obtain ⟨c,g,p,hg,hp,hReg,hPSimple,hDeck,hProj,hPInside,hTrace⟩ :=
    exists_actual_original_cusp_lift_of_smooth_contour Δ F z hz f
      hSimple hSmooth hInside hNonNull hZero
  let γ := positiveCuspDeck Γ c
  have hDeckSign : g = γ ∨ g = γ⁻¹ := by
    dsimp only [γ,positiveCuspDeck]
    split
    · exact hg
    · simpa only [inv_inv, or_comm] using hg
  rcases hDeckSign with h | h
  · refine ⟨c,p,false,hp,hReg,hPSimple,?_,(fun t => hProj t),hPInside,hTrace⟩
    intro t
    change p (t + 1) = γ • p t
    rw [← h]
    exact hDeck t
  · let q (t : ℝ) := p (-t)
    have hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)) := hp.comp contDiff_neg
    have hQReg (t : ℝ) : deriv (fun s => (q s : ℂ)) t ≠ 0 := by
      change deriv (fun s => (p (-s) : ℂ)) t ≠ 0
      rw [deriv_comp_neg (f := fun s : ℝ => (p s : ℂ)), neg_ne_zero]
      exact hReg (-t)
    have hQDeck (t : ℝ) : q (t + 1) = γ • q t := by
      have he := hDeck (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring, h] at he
      change p (-(t + 1)) = γ • p (-t)
      rw [he, smul_inv_smul]
    have hQSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1) := by
      intro a ha b hb he
      have ha' : (0 : ℝ) ≤ a := ha.1
      have hb' : (0 : ℝ) ≤ b := hb.1
      have hShort : max (-a) (-b) < min (-a) (-b) + 1 := by
        rcases le_total a b with hab | hba
        · rw [max_eq_left (neg_le_neg hab), min_eq_right (neg_le_neg hab)]
          linarith only [ha', hb.2]
        · rw [max_eq_right (neg_le_neg hba), min_eq_left (neg_le_neg hba)]
          linarith only [hb', ha.2]
      let f₀ := closedPieceLoopInOrbit f
      have hf₀ : f₀.Simple := fun _ hx _ hy hh => hSimple hx hy (Subtype.ext hh)
      have hInj := (original_short_arc_projection_and_deck_disjointness f₀ hf₀ p
        hProj g hDeck hShort).1
      exact neg_injective (hInj ⟨min_le_left _ _,le_max_left _ _⟩
        ⟨min_le_right _ _,le_max_right _ _⟩ he)
    have hQTrace : range (π ∘ q) = (closedPieceLoopInOrbit f).trace := by
      change range ((π ∘ p) ∘ Neg.neg) = _
      rw [range_comp, neg_surjective.range_eq, image_univ, hTrace]
    refine ⟨c,q,true,hq,hQReg,hQSimple,hQDeck,?_,(fun t => hPInside (-t)),hQTrace⟩
    intro t
    change π (p (- -t.val)) = (f.map t).val
    simpa only [neg_neg] using hProj t

end WP.Spectral.RelativeGeodesic
