import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalWallAxis
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalOrderPSL

/-! Orientation of a nondegenerate triple along the classical FN chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l
open WP.V5.Local.Statements
variable (hL : ∀ i, 0 < L i) (i : Fin n)
open WP.V5.GenuineChildCut


open WP.V5.Local.FullWordCut

namespace OrderTrace

variable {g : ℕ} {D : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D L)

def value (a b c : Deck R.val) (y : BorderedWP.MarkedClass P L) : ℝ :=
  Quot.lift (fun τ : BorderedWP.MarkedRepresentation P L =>
    read (τ.val.hom a) (τ.val.hom b) (τ.val.hom c)) (by
      rintro ρ τ ⟨u,h⟩
      rw [h, h, h]
      simpa only [inv_inv] using
        (read_conjugate (ρ.val.hom a) (ρ.val.hom b) (ρ.val.hom c) u⁻¹).symm) y

theorem value_cont (a b c : Deck R.val) :
    Continuous (value (P := P) (L := L) a b c) := by
  have he (d : Deck R.val) : Continuous (fun τ : BorderedWP.MarkedRepresentation P L =>
      τ.val.hom d) := by
    have h : Continuous (fun τ : Representation R => τ.hom d) :=
      (continuous_apply d).comp continuous_induced_dom
    exact h.comp continuous_subtype_val
  exact continuous_quot_lift _ (read_cont.comp ((he a).prodMk ((he b).prodMk (he c))))

theorem value_lift (a b c : Deck R.val) :
    value a b c (BorderedWP.toMarkedClass ρ) = triple (δ a).val (δ b).val (δ c).val := by
  change read (ρ.val.hom a) (ρ.val.hom b) (ρ.val.hom c) = _
  have he (d : Deck R.val) : (QuotientGroup.mk (δ d).val : PSL2) = ρ.val.hom d := by
    rw [l.projects]
    exact congrArg Subtype.val (l.equivalence.apply_symm_apply (ρ.val.hom.rangeRestrict d))
  rw [← he,← he,← he]
  exact read_proj _ _ _

include F in
theorem preconnected : PreconnectedSpace (BorderedWP.MarkedClass P L) := by
  have : PreconnectedSpace (PositiveFNDomain g n) := by
    have h : fnPositiveCone g n =
        (Set.univ.pi (fun _ : Fin (pantsDimension g n) => Ioi (0 : ℝ))) ×ˢ Set.univ := by
      ext x
      simp [fnPositiveCone]
    apply isPreconnected_iff_preconnectedSpace.mp
    rw [h]
    have ht : Convex ℝ (univ : Set (Fin (pantsDimension g n) → ℝ)) := convex_univ
    exact ((convex_pi (fun _ _ => convex_Ioi (0 : ℝ))).prod ht).isPreconnected
  exact F.chart.symm.surjective.denseRange.preconnectedSpace F.chart.symm.continuous

include F in
theorem sign_constant {a b c : Deck R.val}
    (hne : ∀ τ : BorderedWP.MarkedRepresentation P L,
      value a b c (BorderedWP.toMarkedClass τ) ≠ 0)
    (w y : BorderedWP.MarkedClass P L) : 0 < value a b c w ↔ 0 < value a b c y := by
  have : PreconnectedSpace (BorderedWP.MarkedClass P L) := preconnected F
  suffices ∀ x z : BorderedWP.MarkedClass P L,
      0 < value a b c x → 0 < value a b c z from ⟨this w y, this y w⟩
  intro x z hx
  by_contra! hz
  obtain ⟨u,hu⟩ := intermediate_value_univ₂ (a := z) (b := x)
    (value_cont a b c) (continuous_const (y := (0 : ℝ))) hz hx.le
  obtain ⟨τ,rfl⟩ := Quot.exists_rep u
  exact hne τ hu

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
