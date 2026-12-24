import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalRemark

/-! Equivariance of the signed wall tests under an arbitrary change of marking. -/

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

open WP.V5.Local.WPSource
variable (M : GeometricMarkingGroup P) (φ : M.geometricAut)
variable (τ : BorderedWP.MarkedRepresentation P L)
  (m : SL2Lift (Deck (BorderedWP.markedImage τ))) (z : ℍ)
  (hz : z ∈ interior (coreDomain (Deck (BorderedWP.markedImage τ))))
local notation "ε" => mixedFrickeNativeDeckEquiv τ m
local notation "T" => coreDomain (Deck (BorderedWP.markedImage τ))
local notation "hT" => core_invariant (Deck (BorderedWP.markedImage τ)) m


variable (he : ∀ d, ρ.val.hom (φ.val d) = τ.val.hom d)

include he in
theorem remark_level (a b : Deck R.val) :
    level (φ.val a) (φ.val b) (BorderedWP.toMarkedClass ρ) =
      level a b (BorderedWP.toMarkedClass τ) := by
  change switch (ρ.val.hom _) (ρ.val.hom _) = switch (τ.val.hom _) (τ.val.hom _)
  rw [he,he]

include hL he F in
theorem remark_tests {J K : BoundaryWall T}
    (hr : Runs o ho A (δ (φ.val a))) (hs : Runs o ho B (δ (φ.val b)))
    (hJ : Negative z hz J (ε a)) (hK : Runs z hz K (ε b))
    (h : active (event hT z hz J) K) :
    Negative o ho A (δ (φ.val a)) ∧ active (event hG o ho A) B ∧
    (Negative o ho B (δ (φ.val b)) ↔ Negative z hz K (ε b)) ∧
    (incoming hG A B ↔ incoming hT J K) ∧
    (Touch hG o ho A B ↔ Touch hT z hz J K) := by
  have hj := negative_runs z hz _ hJ
  have ha := run_label τ m z hz hj
  have hb := run_label τ m z hz hK
  have hn : J ≠ K := awake.ne hT z hz J ⟨K,h⟩
  have hn' := (runs_apart ρ l o ho hr hs).mpr
    ((apart_map M φ a b).mpr ((runs_apart τ m z hz hj hK).mp hn))
  have hf := (negative_iff τ m z hz hn.symm hK hj).mp hJ
  refine ⟨?_,?_,?_,?_,?_⟩
  · rwa [negative_iff ρ l o ho hn'.symm hs hr, he, he]
  · rw [active_passing ρ l hL o ho (labelled_map M φ ha) (labelled_map M φ hb) hr hs,
      passing_map ρ M φ τ he]
    exact (active_passing τ m hL z hz ha hb hj hK).mp h
  · rw [negative_iff ρ l o ho hn' hr hs, he, he, negative_iff τ m z hz hn hj hK]
  · rw [incoming_iff ρ l hL o ho (labelled_map M φ ha) hr hs,returns_map,
      incoming_iff τ m hL z hz ha hj hK]
  rw [touch_fixed ρ l hL F o ho hr hs (BorderedWP.toMarkedClass ρ),
    touch_fixed τ m hL F z hz hj hK (BorderedWP.toMarkedClass τ), near_map ρ M φ τ he]

include hL in
theorem remark_root (hφ : φ.val (P.generator i) = P.generator i)
    (h : Negative z hz (cuffWall τ i (hL i)) (ε a)) :
    Runs o ho (cuffWall ρ i (hL i)) (δ (φ.val a)) := by
  rw [root_runs_iff]
  rcases (root_runs_iff τ m z hz i (hL i)).mp (negative_runs z hz _ h) with rfl|rfl
  · exact Or.inl hφ
  exact Or.inr (by rw [map_inv,hφ])

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
