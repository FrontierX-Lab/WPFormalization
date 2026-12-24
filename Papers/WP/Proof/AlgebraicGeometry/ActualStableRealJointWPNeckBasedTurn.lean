import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBasedWaist

/-! Two based short axes in corresponding charts give the same oriented primitive word. -/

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
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "h₁" => stable_succ h
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "β" => Deck (Subtype.val (R₁))
local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "I₁" => Fin (WP.dimension g (n + 1))

theorem based_conjugate (ρ : BorderedWP.MarkedRepresentation (P₁) 0)
    {D E : ReferencePants (R₁) (P₁) g} {i j : I₁} {p q : Fin (n + 1)}
    (hi : BasedWaist D i p q) (hj : BasedWaist E j p q)
    (e : MulAut β) (he : PreservesPeripheralLabels (P₁) e)
    (hl : Brief h ρ (D.axis i).deck) (hr : Brief h ρ (e (E.axis j).deck)) :
    IsConj (D.axis i).deck (e (E.axis j).deck) := by
  obtain ⟨b,hb,hd⟩ := hi
  obtain ⟨d,hd',hu⟩ := hj
  rw [hd] at hl ⊢
  rw [hu,map_mul] at hr ⊢
  obtain ⟨x,hx⟩ := he p
  obtain ⟨y,hy⟩ := he q
  have hp : pslConjugateOrInverse ((P₁).generator p) ((P₁).generator p) := ⟨1,Or.inl (by simp)⟩
  have hq : pslConjugateOrInverse ((P₁).generator q) (e d) :=
    (@pslConjugateOrInverse_equivalence (R₁).val).trans
      (show pslConjugateOrInverse ((P₁).generator q) (e ((P₁).generator q))
        from ⟨y,Or.inl hy⟩) (pslConjugateOrInverse_map e hd')
  obtain ⟨z,hz,hz'⟩ := label_eq.mp (same_label h ρ p q _ _ _ _ hp
    (isConj_iff.mpr ⟨x,hx.symm⟩) hb hq hl hr)
  exact isConj_iff.mpr ⟨z,by rw [hz,hz']; group⟩

theorem based_turn (x : X₁)
    {D E : ReferencePants (R₁) (P₁) g} (F : ClassicalFNCoordinates D 0)
    (B : ClassicalFNCoordinates E 0) {i j : I₁} {p q : Fin (n + 1)}
    (hi : BasedWaist D i p q) (hj : BasedWaist E j p q)
    {M : GeometricMarkingGroup (P₁)} (C : BorderedWP.InversePrecompositionAction (P₁) 0 M)
    (b : MappingClass (P₁) M) (hl : cuff D i x ≤ bound)
    (hr : cuff E j (move (P₁) 0 C b x) ≤ bound) (t : ℝ) :
    cuff E j (move (P₁) 0 C b x) = cuff D i x ∧
      move (P₁) 0 C b (waistTurn F i t x) = waistTurn B j t (move (P₁) 0 C b x) := by
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep x
  change toMarkedClass ρ = x at hρ
  subst x
  obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective b
  change mappingClassOf (P₁) M a = b at ha
  subst b
  have hl' : 0 < cuff D i (toMarkedClass ρ) :=
    ((F.chart _).property i).trans_eq (chart_length F _ i)
  have hr' : 0 < cuff E j (move (P₁) 0 C (mappingClassOf (P₁) M a) (toMarkedClass ρ)) :=
    ((B.chart _).property j).trans_eq (chart_length B _ j)
  rw [← chart_length F,F.actualLength] at hl hl'
  rw [← chart_length B,BorderedWP.move,C.on_representatives,B.actualLength] at hr hr'
  have he := based_conjugate h ρ hi hj (a⁻¹).val ((M.geometric_mem _).mp (a⁻¹).property).1
    ⟨hl',hl⟩ ⟨hr',hr⟩
  simpa only [inv_inv] using waistTurn_marking F B C j i a⁻¹ he t (toMarkedClass ρ)

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
