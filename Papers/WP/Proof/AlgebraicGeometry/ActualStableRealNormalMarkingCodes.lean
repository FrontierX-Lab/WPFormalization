import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalRemarkTests

/-! Both geometric code sets are invariant under re-marking the reference deck group. -/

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


open BasedPair
namespace MarkedGaps
variable {ρ l hL i} (D : MarkedGaps ρ l hL i)
local notation "W" => cuffWall ρ i (hL i)
local notation "V" => Label (Deck R.val)



open OrderTrace

local notation "Rep" => representatives hG D.base D.interior W (L i)
variable {τ : BorderedWP.MarkedRepresentation P L}
    {m : SL2Lift (Deck (BorderedWP.markedImage τ))} (E : MarkedGaps τ m hL i)
    {g : ℕ} {J : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates J L)


open WP.V5.Local.WPSource
variable (M : GeometricMarkingGroup P) (φ : M.geometricAut)
  (he : ∀ d, ρ.val.hom (φ.val d) = τ.val.hom d) (hφ : φ.val (P.generator i) = P.generator i)
local notation "ε" => mixedFrickeNativeDeckEquiv τ m

include F he hφ E in
theorem edge_mark {p : V} (hp : p ∈ range D.edgeCode) :
    mappingClassOf P M φ • p ∈ range D.edgeCode := by
  rw [D.edge_stable E F] at hp
  obtain ⟨e,rfl⟩ := hp
  obtain ⟨a,b,h,ha,hb⟩ := (E.signed_edge e).choose_spec.1
  rw [← show BasedPair.label a b = E.edgeCode e from h,smul_label]
  have hr := remark_root ρ l hL i D.base D.interior M φ τ m E.base E.interior hφ ha
  obtain ⟨K,hK⟩ := runs_label ρ l hL D.base D.interior
    (labelled_map M φ (negative_label τ m E.base E.interior hb))
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := remark_tests ρ l hL F D.base D.interior M φ τ m E.base E.interior he
    hr hK ha (negative_runs _ _ _ hb) e.val.val.property
  exact D.edge_mem h₁ (h₃.mpr hb) h₂ (mt h₄.mp e.property)

include F he hφ E in
theorem bend_mark {p : V} (hp : p ∈ range D.bendCode) :
    mappingClassOf P M φ • p ∈ range D.bendCode := by
  rw [D.bend_stable E F] at hp
  obtain ⟨e,rfl⟩ := hp
  obtain ⟨a,b,h,ha,hb,ht,hs⟩ := E.bend_inner e
  rw [← h,smul_label]
  have hr := remark_root ρ l hL i D.base D.interior M φ τ m E.base E.interior hφ ha
  have hh := negative_label τ m E.base E.interior ha
  have hK := runs_conj τ m hL E.base E.interior hh (negative_runs _ _ _ ha) b
  have hB := runs_conj ρ l hL D.base D.interior (labelled_map M φ hh) hr (φ.val b)
  rw [← map_inv,← map_mul,← map_mul] at hB
  obtain ⟨h₁,h₂,_,_,h₃⟩ := remark_tests ρ l hL F D.base D.interior M φ τ m E.base E.interior he
    hr hB ha hK hb
  exact D.bend_mem ⟨h₁,h₂,mt h₃.mp ht,by rw [remark_level ρ M φ τ he]; exact hs⟩
end MarkedGaps

end WP.Geometry.HyperbolicGaps.Normal
