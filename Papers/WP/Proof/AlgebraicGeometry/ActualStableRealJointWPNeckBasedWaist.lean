import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistMarking

/-! Based representatives with positive first peripheral word for short ordered pairs. -/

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

def BasedWaist {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
    (D : ReferencePants G P g) (i : Fin (WP.dimension g n)) (p q : Fin n) : Prop :=
  ∃ b : Deck G.val, pslConjugateOrInverse (P.generator q) b ∧
    (D.axis i).deck = b * P.generator p

theorem based_moment (ρ : BorderedWP.MarkedRepresentation (P₁) 0)
    (p q : Fin (n + 1)) {R : ℝ} (hr : 0 < R) (hr' : R ≤ 1 / 2) (hm : R ≤ bound)
    (hc : pairMoment p q (toModuli ρ) < R ^ 2 / 2) :
    ∃ d : β, pslConjugateOrInverse ((P₁).generator q) d ∧
      physicalLength (ρ.val.hom (d * (P₁).generator p)) ∈ Ioo 0 R := by
  obtain ⟨a,b,ha,hb,hl,_⟩ := short_moment h ρ p q hr hr' hm hc
  have hs : Brief h ρ (b * a) := ⟨hl.1,hl.2.le.trans hm⟩
  obtain ⟨d,hd,hd'⟩ := normalize_pair h ρ p q a b ha hb hs
  have hu : pslConjugateOrInverse ((P₁).generator p) ((P₁).generator p) := ⟨1,Or.inl (by simp)⟩
  exact ⟨d,hd,(brief_same_length h ρ p q a b _ d ha hb hu hd hs hd').symm ▸ hl⟩

theorem based_read {D : ReferencePants (R₁) (P₁) g} (F : ClassicalFNCoordinates D 0)
    {i : I₁} {p q : Fin (n + 1)} (hw : BasedWaist D i p q) (x : X₁)
    (hu : cuff D i x ≤ 1 / 2) (hl : cuff D i x ≤ bound) :
    cuff D i x ^ 2 / 2 = pairMoment p q (forgetMarking (P₁) 0 x) := by
  obtain ⟨b,hb,he⟩ := hw
  have hp : 0 < cuff D i x := ((F.chart x).property i).trans_eq (chart_length F x i)
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep x
  change toMarkedClass ρ = x at hρ
  subst x
  rw [← chart_length F,F.actualLength,he] at hu hl hp ⊢
  exact brief_moment h ρ p q _ _ ⟨1,Or.inl (by simp)⟩ hb ⟨hp,hl⟩ hu

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
