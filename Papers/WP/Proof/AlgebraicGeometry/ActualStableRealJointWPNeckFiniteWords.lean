import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLocalFrame

/-! Compactness of second peripheral words after a unit shift, locally. -/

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

theorem slide_continuous :
    Continuous (fun p : ℝ × ℝ => ShortExit.slide p.1 p.2) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun p : ℝ × ℝ =>
    (!![1-p.1*p.2,p.1*p.2^2;-p.1,1+p.1*p.2] : Matrix (Fin 2) (Fin 2) ℝ) i j)
  fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop

theorem finite_short_words (i j : Fin (n + 1)) :
    ∃ S : Set β, S.Finite ∧ ∀ᶠ σ in 𝓝 ρ, ∀ b : β,
      pslConjugateOrInverse ((P₁).generator j) b →
      Brief h σ (b * (P₁).generator i) →
      ∃ k : ℤ, ((P₁).generator i) ^ k * b * (((P₁).generator i) ^ k)⁻¹ ∈ S := by
  obtain ⟨K,hK,hf⟩ := local_root_frame h ρ i
  let E (w : SL₂ × ℝ × ℝ) := proj (w.1 * ShortExit.slide w.2.1 w.2.2 * w.1⁻¹)
  have he : Continuous E :=
    QuotientGroup.continuous_mk.comp
      ((continuous_fst.mul (slide_continuous.comp continuous_snd)).mul continuous_fst.inv)
  let B := E '' (K ×ˢ (Icc 4 (81 / 20) ×ˢ Icc 0 1))
  have hc : IsCompact B := (hK.prod (isCompact_Icc.prod isCompact_Icc)).image he
  obtain ⟨W,hW,hs⟩ := actual_fricke_locally_finite_compact_words_of_geometric_limit ρ B hc
    (fun F _ hF => fricke_geometric_limit_eq_actual_range F id ρ hF)
  refine ⟨_,hs,?_⟩
  filter_upwards [hf,hW] with σ hσ hw
  intro b hb hu
  obtain ⟨U,hU,ha⟩ := hσ
  obtain ⟨ht,ht'⟩ := below h σ _ hu.1 hu.2
  rw [map_mul] at ht ht'
  obtain ⟨c,x,hc,hc',hx⟩ := ha.normal_form (peripheral h σ j b hb) ht ht'
  let k : ℤ := -⌊x⌋
  have hk : x + (k : ℝ) ∈ Icc 0 1 := by
    simp only [k,Int.cast_neg,Set.mem_Icc]
    constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]
  let a := (P₁).generator i
  let w := a^k * b * (a^k)⁻¹
  have hv : Reads U (lift σ w) (ShortExit.slide c (x + (k : ℝ))) := by
    simp only [w,a,map_mul,map_inv,map_zpow]
    exact ha.shift hx k
  have ht : proj (inFrame U (lift σ w).val) = proj (ShortExit.slide c (x + (k : ℝ))) := by
    rcases hv with hv|hv
    · exact congrArg proj hv
    exact (congrArg proj hv).trans (projective_class_neg_eq _)
  simp only [inFrame,map_mul,map_inv] at ht
  rw [lift_projects h σ w] at ht
  refine ⟨k,σ,hw,(U,c,x + (k : ℝ)),⟨hU,⟨hc.le,hc'⟩,hk⟩,?_⟩
  change proj (U * ShortExit.slide c (x + (k : ℝ)) * U⁻¹) = σ.val.hom w
  rw [map_mul,map_mul,map_inv,← ht]
  group


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
