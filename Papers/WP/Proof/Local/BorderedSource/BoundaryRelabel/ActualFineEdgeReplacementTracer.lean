import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualNativeFineEdgeTracer
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReplacementPhysicalWords
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.BorderedFourHoledLengthFibre
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Raw
import Papers.WP.Proof.Local.CoreSL.AxisToPSL
import Papers.WP.Proof.Local.SupportConjugation.Axes

/-! The fixed twice-crossing primitive replacement of the actual
four-ended chamber is a physical twist tracer for the chosen cuff only. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.MarkedReference WP.V5.Local.WordMinimum
open WP.V5.Local.CoreSL (axisToPSL)
open WP.V5.Local.CoreMarking (physicalLength_conjugate physicalLength_inv)
open WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut ConvexDomain
open WP.Geometry.HyperbolicCusps WP.External.HyperbolicPacking

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  (E : ReferencePants R P g) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Γ" => R.val
local notation "Δ" => l.group
local notation "A" i:max => (E.axis i)
local notation "C" => actualReferencePantsCut R l P E
local notation "κ" => (C).classes
local notation "F" => orderedCut Δ κ
local notation "π" => OrbitSurface.projection Δ
local notation "β" => peripheralCuspClassEquiv Γ l P

omit [DiscreteTopology l.group] in
private theorem translated_native_axis_deck (d : Δ) (p : PrimitiveAxis (DeckGroup Δ) univ) :
    (deckEquiv Δ).symm (nativeTranslatedPrimitiveAxis Δ d p).deck =
      d*(deckEquiv Δ).symm p.deck*d⁻¹ := by
  change (deckEquiv Δ).symm (((deckEquiv Δ) d)*p.deck*((deckEquiv Δ) d)⁻¹) = _
  simp only [map_mul,map_inv,MulEquiv.symm_apply_apply]

omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
private theorem conjugating_reduced_factor_preserves_noncuff
    (d y q : Δ) (h : y ∉ Subgroup.zpowers q) :
    d*y*d⁻¹ ∉ Subgroup.zpowers (d*q*d⁻¹) := by
  intro hP
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp hP
  apply h
  refine Subgroup.mem_zpowers_iff.mpr ⟨m,(MulAut.conj d).injective ?_⟩
  rw [map_zpow]
  exact hm

set_option maxHeartbeats 2300000 in
-- The native factors and PSL side groups carry several dependent geometric witnesses.
/-- There is a fixed original primitive tracer in the four-ended
chamber. Its actual length has the two-crossing profile at the selected
cuff and stays fixed under each other original reference twist. -/
theorem original_fine_nonloop_edge_has_replacement_length_tracer
    {k : ℕ} (ι : Fin k ↪ Fin (pantsDimension g n))
    (i : Fin (pantsDimension g n)) (hOmit : ∀ j, j ∉ range ι ↔ j = i)
    (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (hNe : let T := cutData Δ κ (C).injective (C).simple (C).disjoint hf β
      T.edgeVertex (i, 0) ≠ T.edgeVertex (i, 1)) :
    ∃ b : PSLAxis Γ,
      (∀ (j : Fin (pantsDimension g n)), i ≠ j → ∀ {L : Fin n → ℝ}
        (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ),
        BorderedWP.PhysicalTwistRelation E j rho tau t →
        physicalLength (tau.val.hom b.deck) = physicalLength (rho.val.hom b.deck)) ∧
      (∀ {L : Fin n → ℝ} (rho : BorderedWP.MarkedRepresentation P L)
        (tau : ℝ → BorderedWP.MarkedRepresentation P L),
        (∀ t, BorderedWP.PhysicalTwistRelation E i rho (tau t) t) →
        ∃ a₀ a₁ a₂ : ℝ, a₀ ≠ 0 ∧ a₁ ≠ 0 ∧
          (∀ t, 2 < |a₀*Real.exp t+a₁*Real.exp (-t)+a₂|) ∧
          ∀ t, physicalLength ((tau t).val.hom b.deck) =
            2*Real.arcosh (|a₀*Real.exp t+a₁*Real.exp (-t)+a₂|/2)) := by
  classical
  have hPants := actual_pants_cut_boundaryCount_eq_three Δ κ (C).injective (C).simple
    (C).disjoint hf β E.stable rfl (C).component_count (C).component_topology
  obtain ⟨b,Y,Z,c,u,v,_,_,_,hProd,hu,hv,huF,hvF,huv,hy,hz,hyN,hzN⟩ :=
    actual_ordered_replacement_reduced_word_in_original_chambers Δ κ
      (C).injective (C).simple (C).disjoint hf β ι i hOmit hNe
      (fun j => ⟨(hPants j).2,(hPants j).1⟩)
  let p := Classes.representative Δ (κ i)
  let q := nativePrimitiveAxis Γ l (A i)
  have hpq : Classes.classOf Δ p = Classes.classOf Δ q := by
    change Classes.classOf Δ (Classes.representative Δ (κ i)) = _
    rw [Classes.class_representative,(C).class_eq i]
    rfl
  obtain ⟨d,hd⟩ := native_same_class_axis_translate Δ p q hpq
  have hWall : axisLift Δ (κ i) d = axisWall (A i) := hd
  have hTrace : Classes.trace Δ (κ i) = π '' range (A i).axis :=
    (projection_axisLift Δ (κ i) d).symm.trans (congrArg (fun s : Set ℍ => π '' s) hWall)
  let Y₁ := d*Y*d⁻¹
  let Z₁ := d*Z*d⁻¹
  obtain ⟨hu',huF',hy'⟩ :=
    translated_native_chamber_frontier_and_stabilizer Δ F (κ i) d Y u hu huF hy
  obtain ⟨hv',hvF',hz'⟩ :=
    translated_native_chamber_frontier_and_stabilizer Δ F (κ i) d Z v hv hvF hz
  have huv' := different_native_chambers_remain_different_under_translation Δ F d u v hu hv huv
  have hSides := fine_native_opposite_stabilizers_mem_physical_sides_at_lift Γ l
    (A i) (E.sides i) F (κ i) (orderedCutEquiv Δ κ (C).injective i).property hTrace d hWall
    (orderedCut_simple Δ κ (C).simple) (orderedCut_disjoint Δ κ (C).disjoint)
    (d • u) (d • v) hu' hv' huF' hvF' huv' Y₁ Z₁ hy' hz'
  let o := nativeTranslatedPrimitiveAxis Δ d p
  have ho : range o.axis = axisWall (A i) := by
    change range ((fun z : ℍ => d • z) ∘ p.axis) = range q.axis
    exact (range_comp _ _).trans hd
  have hyN' : Y₁ ∉ Subgroup.zpowers ((deckEquiv Δ).symm o.deck) := by
    rw [show (deckEquiv Δ).symm o.deck = _ from translated_native_axis_deck l d p]
    exact conjugating_reduced_factor_preserves_noncuff l d Y _ hyN
  have hzN' : Z₁ ∉ Subgroup.zpowers ((deckEquiv Δ).symm o.deck) := by
    rw [show (deckEquiv Δ).symm o.deck = _ from translated_native_axis_deck l d p]
    exact conjugating_reduced_factor_preserves_noncuff l d Z _ hzN
  have hR₀ := original_physical_axis_not_commute_of_native_noncuff_power Γ l
    (A i) (E.sides i) o ho Y₁ hyN'
  have hR₁ := original_physical_axis_not_commute_of_native_noncuff_power Γ l
    (A i) (E.sides i) o ho Z₁ hzN'
  let r := WP.Geometry.ActualOrientedPrimitive.reverseAxis Δ b
  let vB := nativeTranslatedPrimitiveAxis Δ (d*c) r
  let B := axisToPSL Γ l vB
  have hDeck : B.deck = l.equivalence (Y₁*Z₁) := by
    change l.equivalence ((deckEquiv Δ).symm vB.deck) = _
    rw [show (deckEquiv Δ).symm vB.deck = _ from translated_native_axis_deck l (d*c) r]
    apply congrArg l.equivalence
    have hr : (deckEquiv Δ).symm r.deck = ((deckEquiv Δ).symm b.deck)⁻¹ := by
      change (deckEquiv Δ).symm b.deck⁻¹ = _
      rw [map_inv]
    rw [hr]
    calc
      _ = d*(c*((deckEquiv Δ).symm b.deck)⁻¹*c⁻¹)*d⁻¹ := by group
      _ = Y₁*Z₁ := by rw [←hProd]; dsimp [Y₁,Z₁]; group
  refine ⟨B,?_,?_⟩
  · intro j hij L rho tau t hTw
    rw [hDeck]
    exact original_spectator_preserves_native_fine_edge_product E l hij
      d Y₁ Z₁ (d • u) (d • v) hu' hv' huv' huF' hvF' hWall hy' hz' rho tau t hTw
  · intro L rho tau hTw
    obtain ⟨M,hM⟩ : ∃ M : SL(2,ℝ), NormalizesImageAxis rho.val (A i).deck M := by
      obtain ⟨M,h | h⟩ := hTw 0
      · exact ⟨M,h.2.1⟩
      · obtain ⟨T,_,hT⟩ := h
        exact ⟨M,hT.1⟩
    have hDeck₂ : l.equivalence Y₁ * l.equivalence Z₁ = B.deck :=
      (map_mul l.equivalence Y₁ Z₁).symm.trans hDeck.symm
    rcases hSides with ⟨hYL,hZR⟩ | ⟨hYR,hZL⟩
    · exact actual_bordered_twice_crossing_length_exponential_profile E i rho tau l M hM hTw
        B _ _ hDeck₂ hYL hZR hR₀ hR₁
    · let B' := SupportConjugation.conjugateAxis Γ (l.equivalence Z₁) B
      have hDeck' : B'.deck =
          l.equivalence Z₁ * B.deck * (l.equivalence Z₁)⁻¹ := rfl
      have hProd' : l.equivalence Z₁ * l.equivalence Y₁ = B'.deck := by
        rw [hDeck',←hDeck₂]
        group
      obtain ⟨a₀,a₁,a₂,ha₀,ha₁,hT,hL⟩ :=
        actual_bordered_twice_crossing_length_exponential_profile E i rho tau l M hM hTw
          B' _ _ hProd' hZL hYR hR₁ hR₀
      refine ⟨a₀,a₁,a₂,ha₀,ha₁,hT,fun t => ?_⟩
      simpa only [hDeck',map_mul,map_inv,physicalLength_conjugate] using hL t

end WP.V5.BoundaryRelabelProposal
