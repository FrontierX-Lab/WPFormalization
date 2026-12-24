import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckActivePants
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.FrickeCompactWords

/-! Local compactness of normalized frames for a specified positive cusp. -/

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


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (h : 2 < 2 * g + n)

local notation "h₁" => stable_succ h
local notation "P₀" => actualWPPeripheral g n h
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "β" => Deck (Subtype.val (actualWPReference g (n + 1) h₁))
local notation "β₀" => Deck (Subtype.val (actualWPReference g n h))
local notation "S₁" => (Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl))
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
open Leading.Fixed.Trinion.Walk WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
open ShortExit Physical.Surgery Leading.Fixed.Trinion
variable (ρ : BorderedWP.MarkedRepresentation
    (actualWPPeripheral g (n + 1) (stable_succ h)) 0)

open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.BorderedWP.TraceCoordinates
local notation "SL₂" => SL(2, ℝ)
local notation "proj" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "r₁" => actualWPReference g (n + 1) h₁

open WP.V5.Stage1 WP.V5.Stage1.CoherentLift

theorem lift_projects (d : β) : proj (lift ρ d).val = ρ.val.hom d :=
  ((classicalLift (Deck (markedImage ρ)) (markedImage ρ).property.2).projects _).trans
    (lift_eval ρ d)

theorem local_root_frame (i : Fin (n + 1)) :
    ∃ K : Set SL₂, IsCompact K ∧ ∀ᶠ σ in 𝓝 ρ, ∃ U ∈ K,
      Reads U (lift σ ((P₁).generator i)) (unipotent 1) := by
  let a := (P₁).generator i
  let A (σ : Raw) := σ.val.hom a
  have hc : Continuous A := (continuous_representation_evaluation (r₁) a).comp
    continuous_subtype_val
  have hp (σ : Raw) : IsParabolicPSL (A σ) :=
    (σ.property.cusps a).mpr ⟨i,1,1,rfl,by norm_num,by simp [a]⟩
  obtain ⟨C,hC,h₀⟩ := actual_parabolic_unit_frame_continuous_locally
    (hc.continuousAt (x := ρ)) hp
  let B (σ : Raw) := (proj (C σ))⁻¹ * A σ * proj (C σ)
  have hB : ContinuousAt B ρ := by
    have hq : ContinuousAt (fun σ => proj (C σ)) ρ :=
      QuotientGroup.continuous_mk.continuousAt.comp' hC
    exact (hq.inv.mul hc.continuousAt).mul hq
  have he : ∀ᶠ σ in 𝓝 ρ, B σ = B ρ := by
    have hx (u : PSL2) : ∀ᶠ σ in 𝓝 ρ, B σ = u → B σ = B ρ := by
      by_cases hh : B ρ = u
      · exact Eventually.of_forall fun _ h' => h'.trans hh.symm
      exact (hB.tendsto.eventually_ne hh).mono fun _ h' he' => (h' he').elim
    filter_upwards [h₀,hx (proj (unipotent 1)),hx (proj (unipotent (-1)))]
      with σ hs hu hv
    obtain ⟨t,ht,hf⟩ := hs
    rcases (abs_eq (show (0:ℝ) ≤ 1 by norm_num)).mp ht with rfl|rfl
    · apply hu
      simp only [B,hf,inv_mul_cancel_left,mul_assoc,inv_mul_cancel,mul_one]
    apply hv
    simp only [B,hf,inv_mul_cancel_left,mul_assoc,inv_mul_cancel,mul_one]
  obtain ⟨_,U,hU⟩ := root_frame h ρ i
  have hq : A ρ = proj U * proj (unipotent 1) * (proj U)⁻¹ := by
    have hx : proj (inFrame U (lift ρ a).val) = proj (unipotent 1) := by
      rcases hU with hU|hU
      · exact congrArg proj hU
      exact (congrArg proj hU).trans (projective_class_neg_eq _)
    simp only [inFrame,map_mul,map_inv] at hx
    rw [lift_projects h ρ a] at hx
    unfold A
    rw [← hx]
    group
  let T (σ : Raw) := C σ * (C ρ)⁻¹ * U
  obtain ⟨K,hK,hk⟩ := exists_compact_mem_nhds (T ρ)
  have hT : ContinuousAt T ρ := (hC.mul continuousAt_const).mul continuousAt_const
  refine ⟨K,hK,?_⟩
  filter_upwards [he,hT.tendsto.eventually (show ∀ᶠ z in 𝓝 (T ρ), z ∈ K from hk)]
    with σ hs ht
  refine ⟨T σ,ht,sl_mk_eq_sign _ _ ?_⟩
  change proj (inFrame (T σ) (lift σ a).val) = _
  unfold B at hs
  rw [hq] at hs
  simp only [inFrame,T,map_mul,map_inv]
  rw [lift_projects h σ a]
  change (proj (C σ) * (proj (C ρ))⁻¹ * proj U)⁻¹ * A σ *
    (proj (C σ) * (proj (C ρ))⁻¹ * proj U) = proj (unipotent 1)
  rw [show A σ = proj (C σ) * ((proj (C σ))⁻¹ * A σ * proj (C σ)) * (proj (C σ))⁻¹
    by group,hs]
  group


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
