import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingNeckFlow

/-! Obtain primitive integral cuff motions on arbitrary fixed-length slices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements

open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ}



open WP.V5.Local.BorderedSource

def NativePeriod (P : S.Decomposition) (i : Fin (pantsDimension S.g S.n)) (m : ℤ) (u : S.G) :
    Prop :=
  ∃ f : S.M.geometricAut, NativeIntegralCuffWords (D := P) i m f.val ∧
    mappingClassOf S.P S.M f⁻¹ = u

theorem has_native (P : S.Decomposition) (i : Fin (pantsDimension S.g S.n)) (m : ℤ) :
    ∃ u, NativePeriod P i m u := by
  let U : Fixed := ⟨S.g,S.n,S.hs,fun _ => 0,fun _ => le_rfl⟩
  obtain ⟨F⟩ := exists_chart (S := U) P
  obtain ⟨f,h,_⟩ := exists_original_measured_integral_cuff_action (.ofClassical F)
    (BorderedWP.actualZeroSliceIdentification S.P) S.M U.act i m
  exact ⟨_,f,h,rfl⟩

theorem NativePeriod.acts {P : S.Decomposition} {i : Fin (pantsDimension S.g S.n)}
    {m : ℤ} {u : S.G} (h : NativePeriod P i m u)
    (F : BorderedWP.ClassicalFNCoordinates P S.L) (y : S.X) :
    F.chart (u • y) = borderedFNTwistCoordinate i (F.chart y) (m • (F.chart y).val.1 i) := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep y
  change _ = borderedFNTwistCoordinate i _ (m • (F.chart (BorderedWP.toMarkedClass ρ)).val.1 i)
  rw [F.actualLength]
  exact original_integral_cuff_words_move_on_bordered_slice (.ofClassical F) S.act i m f hf ρ

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
