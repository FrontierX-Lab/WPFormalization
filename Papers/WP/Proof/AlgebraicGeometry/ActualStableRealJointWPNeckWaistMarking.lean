import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTransport

/-! The whole physical orbit, including its scale, is natural under changes of marking. -/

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


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
variable {g n : ℕ} {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D E : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "I₀" => Fin d₀

open scoped Pointwise
local notation "S" i:max => ReferencePants.sides D i
local notation "T" j:max => ReferencePants.sides E j

variable (B : ClassicalFNCoordinates E L)
  {M : GeometricMarkingGroup P} (C : BorderedWP.InversePrecompositionAction P L M)

theorem waistTurn_word (j i : I₀) (f : M.geometricAut)
    (ht : (D.axis i).deck = f.val (E.axis j).deck) (t : ℝ) (x : X₀) :
    cuff E j ((move P L C (mappingClassOf P M f⁻¹)) x) = cuff D i x ∧
      (move P L C (mappingClassOf P M f⁻¹)) (waistTurn F i t x) =
        waistTurn B j t ((move P L C (mappingClassOf P M f⁻¹)) x) := by
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep x
  change toMarkedClass ρ = x at hρ
  subst x
  let u (r : Raw) : Raw := ⟨BorderedWP.precompose P L f⁻¹ r,C.admissible f⁻¹ r⟩
  have hu (r : Raw) : (move P L C (mappingClassOf P M f⁻¹)) (toMarkedClass r) =
      toMarkedClass (u r) :=
    C.on_representatives f⁻¹ r
  have hc : cuff E j ((move P L C (mappingClassOf P M f⁻¹)) (toMarkedClass ρ)) =
      cuff D i (toMarkedClass ρ) := by
    rw [hu,← chart_length B,← chart_length F,B.actualLength,F.actualLength,ht]
    rfl
  refine ⟨hc,?_⟩
  obtain ⟨τ,hτ,_⟩ := F.physicalTwists ρ i (t * cuff D i (toMarkedClass ρ))
  have hx : waistTurn F i t (toMarkedClass ρ) = toMarkedClass τ := by
    apply (coords_measurable F).injective
    rw [waistTurn_coords,twist_affine F ρ τ i _ hτ]
  have hv := waist_transport j i f.val ((M.geometric_mem _).mp f.property)
    ht ρ τ (u ρ) (u τ) rfl rfl _ hτ
  apply (coords_measurable B).injective
  rw [waistTurn_coords,hx,hc,hu,hu,twist_affine B _ _ _ _ hv]

theorem waistTurn_marking (j i : I₀) (f : M.geometricAut)
    (ht : IsConj (D.axis i).deck (f.val (E.axis j).deck)) (t : ℝ) (x : X₀) :
    cuff E j ((move P L C (mappingClassOf P M f⁻¹)) x) = cuff D i x ∧
      (move P L C (mappingClassOf P M f⁻¹)) (waistTurn F i t x) =
        waistTurn B j t ((move P L C (mappingClassOf P M f⁻¹)) x) := by
  obtain ⟨d,hd⟩ := isConj_iff.mp ht
  let I : M.geometricAut := ⟨MulAut.conj d⁻¹,M.all_inner d⁻¹⟩
  have hI : I ∈ M.inner := (M.inner_mem I).mpr ⟨d⁻¹,rfl⟩
  let _ : M.inner.Normal := M.inner_normal
  have hOne : mappingClassOf P M I = 1 := (QuotientGroup.eq_one_iff _).mpr hI
  have hOut : mappingClassOf P M ((I*f)⁻¹) = mappingClassOf P M (f⁻¹) := by
    rw [map_inv,map_mul,hOne,one_mul,map_inv]
  have hh : (D.axis i).deck = (I*f).val (E.axis j).deck := by
    change _ = d⁻¹ * f.val (E.axis j).deck * (d⁻¹)⁻¹
    rw [← hd]
    group
  have hh' := waistTurn_word F B C j i (I*f) hh t x
  rw [hOut] at hh'
  exact hh'

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
