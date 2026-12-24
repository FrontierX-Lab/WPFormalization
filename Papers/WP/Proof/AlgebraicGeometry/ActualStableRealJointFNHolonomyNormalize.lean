import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHolonomyObservations

/-! Regular normalization of the same two deck words in moving holonomy families. -/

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

open WP.V5.Local.BorderedWP

def conjugated (u : E → Raw) (Q : E → SL₂) (z : E) :=
  markedFrickeConjugate (proj (Q z))⁻¹ (u z)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem conjugated_hom (u : E → Raw) (Q : E → SL₂) (z : E) (w : Deck G.val) :
    (conjugated u Q z).val.hom w = (proj (Q z))⁻¹ * (u z).val.hom w * proj (Q z) := by
  rw [conjugated,markedFrickeConjugate_hom,inv_inv]

theorem Regular.conjugated_regular {u : E → Raw} {Q : E → SL₂} {x : E} (hu : Regular u x)
    (hQ : Entries Q x) : Regular (conjugated u Q) x := by
  have hf : Liftable (fun z => proj (Q z)) x :=
    ⟨Q,hQ,Eventually.of_forall fun _ => rfl⟩
  intro w
  exact ((hf.inv.mul (hu w)).mul hf).congr (Eventually.of_forall
    fun z => (conjugated_hom _ _ z w).symm)

namespace Pair
variable (Q : Pair P L)

theorem upper_ne (u : Raw) (l : ℝ) (B : SL₂) (hl : 0 < l)
    (ha : u.val.hom Q.a = proj (axialDiagonal l)) (hb : proj B = u.val.hom Q.b)
    (ht : 2 ≤ Matrix.trace B.val) : B 0 1 ≠ 0 := by
  let Γ := u.val.hom.range
  let _ : DiscreteTopology Γ := u.property.discrete
  refine actual_discrete_axial_pair_upper_ne_zero Γ l hl B
    ⟨Q.a,ha⟩ ⟨Q.b,hb.symm⟩ ht ?_
  change ¬ Commute (proj (axialDiagonal l)) (proj B)
  rw [← ha,hb]
  exact Q.independent u

theorem diagonalized {u : E → Raw} {x : E} (hu : Regular u x) :
    ∃ v : E → Raw, Regular v x ∧ (∀ z, BorderedWP.toMarkedClass (v z) =
      BorderedWP.toMarkedClass (u z)) ∧ ∀ᶠ z in 𝓝 x,
        ∃ l : ℝ, 0 < l ∧ (v z).val.hom Q.a = proj (axialDiagonal l) := by
  obtain ⟨C,hC,hf⟩ := (hu Q.a).frame (Q.first _)
  refine ⟨_,hu.conjugated_regular hC,fun z => toMarkedClass_markedFrickeConjugate _ _,?_⟩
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

theorem local_normalized {u : E → Raw} {x : E} (hu : Regular u x) :
    ∃ v : E → Raw, Regular v x ∧ (∀ z, BorderedWP.toMarkedClass (v z) =
      BorderedWP.toMarkedClass (u z)) ∧ ∀ᶠ z in 𝓝 x,
      ActualMarkedFrickePairNormalized Q.a Q.b (v z) := by
  obtain ⟨v,hv,hvu,hd⟩ := Q.diagonalized hu
  obtain ⟨B,hB,ht,hb⟩ := (hv Q.b).positive (Q.second _)
  obtain ⟨l,hl,ha⟩ := hd.self_of_nhds
  have hn := Q.upper_ne _ l (B x) hl ha hb.self_of_nhds ht.le
  let t := fun z => Real.log |B z 0 1|
  have hs : ContDiffAt ℝ 1 t x :=
    ((hB 0 1).abs (n := 1) hn).log (abs_ne_zero.mpr hn)
  let C := fun z => axialDiagonal (t z)
  have hC : Entries C x := Entries.diag hs
  refine ⟨_,hv.conjugated_regular hC,
    fun z => (toMarkedClass_markedFrickeConjugate _ _).trans (hvu z),?_⟩
  filter_upwards [hd,hb,(hB 0 1).continuousAt.eventually_ne hn] with z hz he hne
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

end Pair

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
