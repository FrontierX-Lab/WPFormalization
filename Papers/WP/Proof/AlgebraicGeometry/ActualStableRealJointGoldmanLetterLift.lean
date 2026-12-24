import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReturnSide

/-! Solve for the stable letter using one frame and a signed axial displacement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

local notation "SL₂" => SL(2, ℝ)
local notation "mD" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))
local notation "up" => ((0, 1, 0, 1) : Slot)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {l t : E → ℝ} {B : E → SL(2, ℝ)}

open WP.V5.Local.CoreMarking (physicalLength_conjugate)

theorem read_letter {l : ℝ} (hl : 0 < l) (d w k : PSL2)
    (hf : d⁻¹ * proj (mD l) * d = k * proj (mD l) * k⁻¹)
    (hw : 0 < Holonomy.test up w) :
    let c := k⁻¹ * (d⁻¹ * w * d) * k
    let t := (Real.log (Holonomy.test up w) - Real.log (Holonomy.test up c)) / 2
    0 < Holonomy.test up c ∧ d = proj (mD t) * k⁻¹ := by
  have he : proj (mD l) = (d * k) * proj (mD l) * (d * k)⁻¹ := by
    calc
      _ = d * (d⁻¹ * proj (mD l) * d) * d⁻¹ := by group
      _ = _ := by rw [hf]; group
  obtain ⟨s, hs⟩ := exists_projective_axial_frame_translation l hl (d * k) he
  change d * k = proj (mD s) at hs
  let c := k⁻¹ * (d⁻¹ * w * d) * k
  have hw' : Holonomy.test up w = Real.exp (2 * s) * Holonomy.test up c := by
    rw [← diagonal_upper, ← hs]
    exact congrArg (Holonomy.test up) (by unfold c; group)
  have hc : 0 < Holonomy.test up c :=
    pos_of_mul_pos_right (hw.trans_eq hw') (Real.exp_pos _).le
  refine ⟨hc, ?_⟩
  have ht : (Real.log (Holonomy.test up w) - Real.log (Holonomy.test up c)) / 2 = s := by
    rw [hw', Real.log_mul (Real.exp_ne_zero _) hc.ne', Real.log_exp]
    ring
  change d = proj (mD ((Real.log (Holonomy.test up w) - Real.log (Holonomy.test up c)) / 2))
    * k⁻¹
  rw [ht, ← hs, mul_inv_cancel_right]

theorem letter_lift {d w : E → PSL2} (hl : ∀ z, 0 < l z)
    (hv : Liftable (fun z => (d z)⁻¹ * proj (mD (l z)) * d z) p)
    (hu : Liftable (fun z => (d z)⁻¹ * w z * d z) p)
    (hs : ContDiffAt ℝ 1 (fun z => Holonomy.test up (w z)) p)
    (hp : 0 < Holonomy.test up (w p)) : Liftable d p := by
  have ha : IsAxial ((d p)⁻¹ * proj (mD (l p)) * d p) := by
    simpa only [inv_inv] using SupportConjugation.isAxial_conjugate (d p)⁻¹
      (proj (mD (l p)))
      (isAxial_actual_positive_diagonal _ (hl p))
  obtain ⟨A, hA, he⟩ := hv.frame ha
  let k z := proj (A z)
  have hk : Liftable k p := ⟨_, hA, Eventually.of_forall fun _ => rfl⟩
  let c z := (k z)⁻¹ * ((d z)⁻¹ * w z * d z) * k z
  have hc : ContDiffAt ℝ 1 (fun z => Holonomy.test up (c z)) p :=
    test_regular ((hk.inv.mul hu).mul hk) up
  let t z := (Real.log (Holonomy.test up (w z)) - Real.log (Holonomy.test up (c z))) / 2
  have h : ∀ᶠ z in 𝓝 p, 0 < Holonomy.test up (c z) ∧ d z = proj (mD (t z)) * (k z)⁻¹ := by
    filter_upwards [he, hs.continuousAt.eventually (lt_mem_nhds hp)] with z hz hz'
    refine read_letter (hl z) _ _ _ ?_ hz'
    have hh := hz.2
    have hu' : physicalLength (proj (mD (l z))) = l z :=
      (translationLength_diagonal _).trans (abs_of_pos (hl z))
    have hm := physicalLength_conjugate (proj (mD (l z))) (d z)⁻¹
    rw [inv_inv, hu'] at hm
    rw [hm] at hh
    change _ = proj (A z * mD (l z) * (A z)⁻¹) at hh
    rw [map_mul, map_mul, map_inv] at hh
    exact hh
  have ht : ContDiffAt ℝ 1 t p := ((hs.log hp.ne').sub
    (hc.log h.self_of_nhds.1.ne')).div_const 2
  have hd : Liftable (fun z => proj (mD (t z))) p :=
    ⟨_, Entries.diag ht, Eventually.of_forall fun _ => rfl⟩
  exact (hd.mul hk.inv).congr (h.mono fun _ hz => hz.2.symm)

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
