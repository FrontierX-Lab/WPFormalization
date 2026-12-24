import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBoundarySigns

/-! A signed active edge can be realized with the same two words in every marked core. -/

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

variable (o : ℍ) (ho : o ∈ interior (coreDomain (Deck (BorderedWP.markedImage ρ))))

variable {a b c : Deck R.val}

variable {A B : BoundaryWall (coreDomain (Deck (BorderedWP.markedImage ρ)))}

def returns (a b : Deck R.val) : Prop := ∃ d, ¬ apart (d * a * d⁻¹) b

include hL in
theorem incoming_iff (ha : labelled P a) (hA : Runs o ho A (δ a)) (hB : Runs o ho B (δ b)) :
    incoming hG A B ↔ returns a b := by
  unfold incoming returns
  rw [(δ).surjective.exists]
  apply exists_congr
  intro d
  rw [← runs_apart ρ l o ho (runs_conj ρ l hL o ho ha hA d) hB, not_not]

variable (τ : BorderedWP.MarkedRepresentation P L)
  (m : SL2Lift (Deck (BorderedWP.markedImage τ))) (z : ℍ)
  (hz : z ∈ interior (coreDomain (Deck (BorderedWP.markedImage τ))))
local notation "ε" => mixedFrickeNativeDeckEquiv τ m
local notation "T" => coreDomain (Deck (BorderedWP.markedImage τ))
local notation "hT" => core_invariant (Deck (BorderedWP.markedImage τ)) m

include hL F in
theorem transport {J K : BoundaryWall T} (hne : A ≠ B)
    (hA : Negative o ho A (δ a)) (hB : Negative o ho B (δ b))
    (hJ : Runs z hz J (ε a)) (hK : Runs z hz K (ε b)) :
    Negative z hz J (ε a) ∧ Negative z hz K (ε b) ∧
      (active (event hG o ho A) B ↔ active (event hT z hz J) K) ∧
      (incoming hG A B ↔ incoming hT J K) := by
  have ha := negative_label ρ l o ho hA
  have hb := negative_label ρ l o ho hB
  have h₁ := negative_runs o ho A hA
  have h₂ := negative_runs o ho B hB
  have hn := (runs_apart ρ l o ho h₁ h₂).mp hne
  have hk := (runs_apart τ m z hz hJ hK).mpr hn
  refine ⟨?_,?_,?_,?_⟩
  · exact (negative_iff τ m z hz hk.symm hK hJ).mpr (flag_transfer ρ hL F hb ha
      ((runs_apart ρ l o ho h₂ h₁).mp hne.symm) ((negative_iff ρ l o ho hne.symm h₂ h₁).mp hA) τ)
  · exact (negative_iff τ m z hz hk hJ hK).mpr
      (flag_transfer ρ hL F ha hb hn ((negative_iff ρ l o ho hne h₁ h₂).mp hB) τ)
  · exact (active_fixed ρ l hL F o ho ha hb h₁ h₂ _).trans
      (active_passing τ m hL z hz ha hb hJ hK).symm
  rw [incoming_iff ρ l hL o ho ha h₁ h₂,incoming_iff τ m hL z hz ha hJ hK]

include hL F in
theorem transport_edge (hA : Negative o ho (cuffWall ρ i (hL i)) (δ a))
    (hB : Negative o ho B (δ b)) (h : active (event hG o ho (cuffWall ρ i (hL i))) B)
    (hn : ¬incoming hG (cuffWall ρ i (hL i)) B) :
    Negative z hz (cuffWall τ i (hL i)) (ε a) ∧ ∃ K : BoundaryWall T, Negative z hz K (ε b) ∧
      active (event hT z hz (cuffWall τ i (hL i))) K ∧ ¬incoming hT (cuffWall τ i (hL i)) K := by
  have hJ := (root_runs_iff τ m z hz i (hL i)).mpr
    ((root_runs_iff ρ l o ho i (hL i)).mp (negative_runs o ho _ hA))
  obtain ⟨K,hK⟩ := runs_label τ m hL z hz (negative_label ρ l o ho hB)
  have he := awake.ne hG o ho (cuffWall ρ i (hL i)) ⟨B,h⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := transport ρ l hL F o ho τ m z hz he hA hB hJ hK
  exact ⟨h₁,K,h₂,h₃.mp h,mt h₄.mpr hn⟩

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
