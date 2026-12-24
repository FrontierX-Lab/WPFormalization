import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistShores

/-! Physical twist is natural under oriented transport of the primitive deck element. -/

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

theorem waist_transport (j i : I₀)
    (e : MulAut Word) (he : GeometricMarkingChange P e)
    (ht : (D.axis i).deck = e (E.axis j).deck) (ρ τ x y : Raw)
    (hx : x.val.hom = ρ.val.hom.comp e.toMonoidHom)
    (hy : y.val.hom = τ.val.hom.comp e.toMonoidHom)
    (t : ℝ) (hw : BorderedWP.PhysicalTwistRelation D i ρ τ t) :
    BorderedWP.PhysicalTwistRelation E j x y t := by
  obtain ⟨hL,hR,hS⟩ := waist_shores j i e he ht
  obtain ⟨A,h⟩ := hw
  have hNorm (hA : NormalizesImageAxis ρ.val (D.axis i).deck A) :
      NormalizesImageAxis x.val (E.axis j).deck A := by
    change 0 < physicalLength (x.val.hom (E.axis j).deck) ∧
      x.val.hom (E.axis j).deck =
        physicalAxisTranslation A (physicalLength (x.val.hom (E.axis j).deck))
    rw [hx,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,← ht]
    exact hA
  refine ⟨A,?_⟩
  rcases h with h|⟨U,_,h⟩
  · obtain hB|⟨B,_⟩ := E.presentation j
    · refine Or.inl ⟨hB,hNorm h.2.1,fun v => ?_,fun v => ?_⟩
      · rw [hx,hy]
        exact h.2.2.1 ⟨e v.val,hL v.val v.property⟩
      rw [hx,hy]
      exact h.2.2.2 ⟨e v.val,hR v.val v.property⟩
    exact (h.1.1 _ ((hS _).mp B.sideImage)).elim
  obtain hB|⟨B,hB⟩ := E.presentation j
  · obtain ⟨u,hu⟩ := e.surjective U.stableLetter
    exact (hB.1 u ((hS _).mpr (by rw [hu]; exact U.sideImage))).elim
  refine Or.inr ⟨B,hB,hNorm h.1,fun v => ?_,?_⟩
  · rw [hx,hy]
    exact h.2.1 ⟨e v.val,hL v.val v.property⟩
  let k := U.stableLetter⁻¹ * e B.stableLetter
  have hk : k ∈ FN.componentStabilizer (D.axis i) (S i).left := by
    change k • FN.componentRegion (D.axis i) (S i).left = _
    unfold k
    rw [mul_smul,inv_smul_eq_iff,(hS _).mp B.sideImage]
    exact U.sideImage.symm
  have hK : τ.val.hom k = ρ.val.hom k := h.2.1 ⟨k,hk⟩
  have hv : U.stableLetter * k = e B.stableLetter := by unfold k; group
  change y.val.hom B.stableLetter = physicalAxisTranslation A t * x.val.hom B.stableLetter
  rw [hx,hy]
  change τ.val.hom (e B.stableLetter) = physicalAxisTranslation A t * ρ.val.hom (e B.stableLetter)
  rw [← hv,map_mul τ.val.hom,map_mul ρ.val.hom,h.2.2,hK,mul_assoc]

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
