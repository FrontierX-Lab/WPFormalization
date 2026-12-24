import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRelative

/-! Extract a differentiable conjugator for a normalized Fricke representative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Goldman



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)


open WP.V5.Local.BorderedWP

variable (Q : Pair P L)

theorem initial_gauge {u : E → Raw} {x : E} (hu : Regular u x) :
    ∃ C : E → SL₂, Entries C x ∧ ∀ᶠ z in 𝓝 x,
        ∃ l : ℝ, 0 < l ∧ (conjugated u C z).val.hom Q.a = proj (axialDiagonal l) := by
  obtain ⟨C,hC,hf⟩ := (hu Q.a).frame (Q.first _)
  refine ⟨C,hC,?_⟩
  filter_upwards [hf] with z hz
  let l := physicalLength ((u z).val.hom Q.a)
  refine ⟨l,hz.1,?_⟩
  have he : (u z).val.hom Q.a = proj (C z * axialDiagonal l * (C z)⁻¹) := hz.2
  rw [conjugated_hom,he,map_mul,map_mul,map_inv]
  group

private theorem diag_commute (t l : ℝ) :
    Commute (axialDiagonal t) (axialDiagonal l) := by
  apply Subtype.ext
  change (axialDiagonal t).val * (axialDiagonal l).val =
    (axialDiagonal l).val * (axialDiagonal t).val
  simp only [WP.Geometry.HyperbolicModel.Axial.diagonal,Matrix.SpecialLinearGroup.diag2,
    Matrix.SpecialLinearGroup.diag2n,
    Matrix.diagonal_mul_diagonal,mul_comm]

theorem local_gauge {u : E → Raw} {x : E} (hu : Regular u x) :
    ∃ f : E → PSL2, Liftable f x ∧ ∀ᶠ z in 𝓝 x, ∀ b,
      (Q.normalizedRep (toMarkedClass (u z))).val.hom b =
        f z * (u z).val.hom b * (f z)⁻¹ := by
  obtain ⟨A,hA,hd⟩ := initial_gauge Q hu
  let v := conjugated u A
  have hv : Regular v x := hu.conjugated_regular hA
  obtain ⟨B,hB,ht,hb⟩ := (hv Q.b).positive (Q.second _)
  obtain ⟨l,hl,ha⟩ := hd.self_of_nhds
  have hn := Q.upper_ne _ l (B x) hl ha hb.self_of_nhds ht.le
  let t := fun z => Real.log |B z 0 1|
  have hs : ContDiffAt ℝ 1 t x :=
    ((hB 0 1).abs (n := 1) hn).log (abs_ne_zero.mpr hn)
  let C := fun z => axialDiagonal (t z)
  have hC : Entries C x := Entries.diag hs
  have hf : Liftable (fun z => proj (A z)) x := ⟨_,hA,Eventually.of_forall fun _ => rfl⟩
  have hg : Liftable (fun z => proj (C z)) x := ⟨_,hC,Eventually.of_forall fun _ => rfl⟩
  refine ⟨_,hg.inv.mul hf.inv,?_⟩
  filter_upwards [hd,hb,(hB 0 1).continuousAt.eventually_ne hn] with z hz he hne
  have hh : Q.normalizedRep (toMarkedClass (u z)) = conjugated v C z := by
    apply actual_marked_fricke_pair_normalized_unique Q.a Q.b _ _
      (Q.normalized (toMarkedClass (u z))).choose_spec.2
    swap
    · exact (Q.normalized _).choose_spec.1.trans
        ((toMarkedClass_markedFrickeConjugate _ _).trans
          (toMarkedClass_markedFrickeConjugate _ _)).symm
    change ∃ r, 0 < r ∧ (v z).val.hom Q.a = proj (axialDiagonal r) at hz
    obtain ⟨r,hr',hr⟩ := hz
    refine ⟨r,(C z)⁻¹ * B z * C z,hr',?_,?_,?_⟩
    · rw [axial_diagonal_frame_upper_entry,abs_mul,abs_of_pos (Real.exp_pos _)]
      unfold t
      rw [Real.exp_neg,Real.exp_log (abs_pos.mpr hne),inv_mul_cancel₀ (abs_ne_zero.mpr hne)]
    · rw [conjugated_hom,hr,← map_inv,← map_mul,← map_mul,mul_assoc,← (diag_commute _ _).eq,
        inv_mul_cancel_left]
      rfl
    rw [conjugated_hom,← he,← map_inv,← map_mul,← map_mul]
    rfl
  intro b
  rw [hh,conjugated_hom,show v = conjugated u A from rfl,conjugated_hom]
  group


end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
