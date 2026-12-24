import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSourceMarking
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutMarkedEquivarianceBetween
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSimpleCuffSides
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffTreeReadout
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.DeckParabolicCharacterization

/-! An original WP reference cuff becomes the literal physical axis
on the finite BC model, with both actual chamber groups transported. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.V5.Local.BasedCarrier (IsAxial axial_ne_one)
open WP.V5.Local.CuspLabels (parabolic_not_axial)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)
open WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicModel.Axial.Classification

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot OpeningHead

private theorem marked_cuff_transport_amalgam {A B : SurfaceGroup}
    {a : PSLAxis A} (D : CutSides a) (hSep : SeparatingPresentation.{0} D)
    (E : Deck A ≃* Deck B) (L R W : Subgroup (Deck B)) (hWL : W ≤ L) (hWR : W ≤ R)
    (hL : ∀ d : Deck A, d ∈ FN.componentStabilizer a D.left ↔ E d ∈ L)
    (hR : ∀ d : Deck A, d ∈ FN.componentStabilizer a D.right ↔ E d ∈ R)
    (hW : ∀ d : Deck A, d ∈ FN.wallStabilizer a → E d ∈ W)
    (K : Type) [Group K] (f : L →* K) (g : R →* K)
    (hGlue : ∀ d : W, f (Subgroup.inclusion hWL d) = g (Subgroup.inclusion hWR d)) :
    ∃! h : Deck B →* K, (∀ d : L, h d.val = f d) ∧ ∀ d : R, h d.val = g d := by
  let l := (E.toMonoidHom.comp (FN.componentStabilizer a D.left).subtype).codRestrict L
    (fun d => (hL d.val).mp d.property)
  let r := (E.toMonoidHom.comp (FN.componentStabilizer a D.right).subtype).codRestrict R
    (fun d => (hR d.val).mp d.property)
  obtain ⟨H,hH,hUnique⟩ := hSep.2 K (f.comp l) (g.comp r)
    (fun d => hGlue ⟨E d.val,hW d.val d.property⟩)
  let q := H.comp E.symm.toMonoidHom
  have hL' (d : L) : E.symm d.val ∈ FN.componentStabilizer a D.left := by
    apply (hL _).mpr
    rw [E.apply_symm_apply]
    exact d.property
  have hR' (d : R) : E.symm d.val ∈ FN.componentStabilizer a D.right := by
    apply (hR _).mpr
    rw [E.apply_symm_apply]
    exact d.property
  refine ⟨q,⟨fun d => ?_,fun d => ?_⟩,?_⟩
  · have he := hH.1 ⟨E.symm d.val,hL' d⟩
    change q d.val = f (l ⟨E.symm d.val,hL' d⟩) at he
    rwa [show l ⟨E.symm d.val,hL' d⟩ = d from Subtype.ext (E.apply_symm_apply _)] at he
  · have he := hH.2 ⟨E.symm d.val,hR' d⟩
    change q d.val = g (r ⟨E.symm d.val,hR' d⟩) at he
    rwa [show r ⟨E.symm d.val,hR' d⟩ = d from Subtype.ext (E.apply_symm_apply _)] at he
  · intro p hp
    have he : p.comp E.toMonoidHom = H :=
      hUnique _ ⟨fun d => hp.1 (l d),fun d => hp.2 (r d)⟩
    ext d
    have hf := DFunLike.congr_fun he (E.symm d)
    change p (E (E.symm d)) = q d at hf
    rwa [E.apply_symm_apply] at hf

set_option maxHeartbeats 1300000 in
-- The PSL mark transports two genuine full wall sides with their actual stabilizers.
/-- A cusped geometric marking transports the original simple cuff
and its two geometric chamber subgroups, with one possible side reversal. -/
theorem exists_actual_finite_wp_marked_single_cuff_transport_with_presentation
    {A : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem A.val n} (ρ : MarkedRepresentation P)
    {Λ : SurfaceGroup} (E : Deck A.val ≃* Deck Λ) (hE : ∀ d, ρ.val.hom d = (E d : PSL2))
    (a : PSLAxis A.val) (D : CutSides a)
    (hSimple : InjOn (projection A.val ∘ a.axis) (Ico 0 a.period)) :
    ∃ (b : PSLAxis Λ) (T : CutSides b) (ε : Bool),
      b.deck = E a.deck ∧ InjOn (projection Λ ∘ b.axis) (Ico 0 b.period) ∧
      (∀ d : Deck A.val, d ∈ FN.componentStabilizer a D.left ↔
        E d ∈ FN.componentStabilizer b (if ε then T.right else T.left)) ∧
      (∀ d : Deck A.val, d ∈ FN.componentStabilizer a D.right ↔
        E d ∈ FN.componentStabilizer b (if ε then T.left else T.right)) ∧
      (SeparatingPresentation.{0} D → SeparatingPresentation.{0} T) := by
  classical
  obtain ⟨F,hF,hAct₀⟩ := ρ.property.marking
  have hAct (d : Deck A.val) (z : ℍ) : F ((d : PSL2) • z) = (E d : PSL2) • F z := by
    rw [←hE]
    exact hAct₀ d z
  have hAx₀ : IsAxial (a.deck : PSL2) :=
    ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  have hAx : IsAxial (E a.deck : PSL2) := by
    by_contra hn
    have hne : (E a.deck : PSL2) ≠ 1 := by
      intro he
      have he' : E a.deck = E 1 := by
        apply Subtype.ext
        rw [map_one]
        exact he
      exact axial_ne_one hAx₀ (congrArg Subtype.val (E.injective he'))
    have hPar := (parabolic_iff_not_axial_of_deck Λ _ (E a.deck).property hne).mpr hn
    rw [←hE a.deck] at hPar
    exact parabolic_not_axial ((ρ.property.typePreserving a.deck).mp hPar) hAx₀
  let a₁ : Fin 1 → PSLAxis A.val := fun _ => a
  have ha₁ : IsSimpleCut A.val a₁ :=
    ⟨fun _ => hSimple,fun j k hj => (hj (Subsingleton.elim j k)).elim⟩
  obtain ⟨b₀,hWord₀,hb₀⟩ := exists_geometrically_transported_simple_axes
    A.val Λ a₁ ha₁ E F hAct (fun _ => hAx)
  let b := b₀ 0
  let b₁ : Fin 1 → PSLAxis Λ := fun _ => b
  have hb₁ : IsSimpleCut Λ b₁ :=
    ⟨fun _ => hb₀.1 0,fun j k hj => (hj (Subsingleton.elim j k)).elim⟩
  have hWord (j : Fin 1) : (b₁ j).deck = E (a₁ j).deck := hWord₀ 0
  obtain ⟨T⟩ := actual_simple_psl_cuff_sides Λ b (hb₁.1 0)
  obtain ⟨C,hC,hFront⟩ := exists_original_transported_chamber_equiv
    A.val Λ a₁ b₁ ha₁ hb₁ 0 E hWord A.property.2 F hF hAct
  let U := actualSingleCutComponentEquiv A.val a
  let V := actualSingleCutComponentEquiv Λ b
  let K := U.trans (C.trans V.symm)
  have hKU (c : FN.CutComponent a) : V (K c) = C (U c) :=
    V.apply_symm_apply (C (U c))
  have hStab (c : FN.CutComponent a) (d : Deck A.val) :
      d ∈ FN.componentStabilizer a c ↔ E d ∈ FN.componentStabilizer b (K c) := by
    rw [←actualSingleCutComponentEquiv_stabilizer A.val a c,
      ←actualSingleCutComponentEquiv_stabilizer Λ b (K c)]
    change componentAction A.val a₁ d (U c) = U c ↔
      componentAction Λ b₁ (E d) (V (K c)) = V (K c)
    rw [hKU,←hC]
    exact ⟨congrArg C,fun h => C.injective h⟩
  let L := orderedLiftedWall A.val a₁ 0 1
  let M := orderedLiftedWall Λ b₁ 0 1
  have hL : L.val = axisWall a := by
    change (fun z : ℍ => ((1 : Deck A.val) : PSL2) • z) '' range a.axis = _
    simp [axisWall]
  have hM : M.val = axisWall b := by
    change (fun z : ℍ => ((1 : Deck Λ) : PSL2) • z) '' range b.axis = _
    simp [axisWall]
  have hLM : originalTransportedWallEquiv A.val Λ a₁ b₁ ha₁ hb₁ E hWord L = M := by
    convert originalTransportedWallEquiv_ordered A.val Λ a₁ b₁ ha₁ hb₁ E hWord 0 1 using 1
    simp [M]
  have hInc (c : FN.CutComponent a) (hc : axisWall a ⊆ frontier (FN.componentRegion a c)) :
      M.val ⊆ frontier (CutTree.componentRegion Λ b₁ (C (U c))) := by
    rw [←hLM]
    apply (hFront (U c) L).mp
    rw [hL,actualSingleCutComponentEquiv_region]
    exact hc
  have hTL : M.val ⊆ frontier (CutTree.componentRegion Λ b₁ (V T.left)) := by
    rw [hM,actualSingleCutComponentEquiv_region]
    exact T.leftFrontier
  have hTR : M.val ⊆ frontier (CutTree.componentRegion Λ b₁ (V T.right)) := by
    rw [hM,actualSingleCutComponentEquiv_region]
    exact T.rightFrontier
  have hNe : U D.left ≠ U D.right := (actual_single_cuff_tree_readout A.val a D hSimple).2.1.1
  have hTN : V T.left ≠ V T.right := (actual_single_cuff_tree_readout Λ b T (hb₁.1 0)).2.1.1
  have hEdge (d : Deck A.val) (hd : d ∈ FN.wallStabilizer a) :
      E d ∈ FN.wallStabilizer b := by
    rw [D.edgeCyclic] at hd
    obtain ⟨j,hj⟩ := hd
    rw [T.edgeCyclic]
    refine ⟨j,?_⟩
    change b.deck ^ j = E d
    rw [show b.deck = E a.deck from hWord 0,←map_zpow]
    exact congrArg E hj
  have hNo (hSep : IsSeparatingCut D) (d : Deck A.val) :
      componentAction A.val a₁ d (U D.left) ≠ U D.right := by
    intro he
    apply hSep d
    have hReg := congrArg (CutTree.componentRegion A.val a₁) he
    rw [CutTree.componentRegion_move,actualSingleCutComponentEquiv_region,
      actualSingleCutComponentEquiv_region] at hReg
    exact hReg
  have hDown (d : Deck Λ) (he : (fun z : ℍ => (d : PSL2) • z) '' FN.componentRegion b T.left =
      FN.componentRegion b T.right) :
      componentAction Λ b₁ d (V T.left) = V T.right := by
    apply CutTree.componentRegion_injective Λ b₁
    rw [CutTree.componentRegion_move,actualSingleCutComponentEquiv_region,
      actualSingleCutComponentEquiv_region]
    exact he
  rcases same_wall_neighbor_pairs Λ b₁ hb₁ M
    (fun he => hNe (C.injective he)) hTN (hInc D.left D.leftFrontier)
    (hInc D.right D.rightFrontier) hTL hTR with h | h
  · have hLeft := V.injective ((hKU D.left).trans h.1)
    have hRight := V.injective ((hKU D.right).trans h.2)
    have hA (d : Deck A.val) :
        d ∈ FN.componentStabilizer a D.left ↔ E d ∈ FN.componentStabilizer b T.left := by
      simpa only [hLeft] using hStab D.left d
    have hB (d : Deck A.val) :
        d ∈ FN.componentStabilizer a D.right ↔ E d ∈ FN.componentStabilizer b T.right := by
      simpa only [hRight] using hStab D.right d
    refine ⟨b,T,false,hWord 0,hb₁.1 0,hA,hB,fun hSep => ⟨?_,?_⟩⟩
    · intro d hd
      apply hNo hSep.1 (E.symm d)
      apply C.injective
      rw [hC,E.apply_symm_apply,h.1,h.2]
      exact hDown d hd
    · exact marked_cuff_transport_amalgam D hSep E _ _ _
        T.edgeLeft T.edgeRight hA hB hEdge
  · have hLeft := V.injective ((hKU D.left).trans h.1)
    have hRight := V.injective ((hKU D.right).trans h.2)
    have hA (d : Deck A.val) :
        d ∈ FN.componentStabilizer a D.left ↔ E d ∈ FN.componentStabilizer b T.right := by
      simpa only [hLeft] using hStab D.left d
    have hB (d : Deck A.val) :
        d ∈ FN.componentStabilizer a D.right ↔ E d ∈ FN.componentStabilizer b T.left := by
      simpa only [hRight] using hStab D.right d
    refine ⟨b,T,true,hWord 0,hb₁.1 0,hA,hB,fun hSep => ⟨?_,?_⟩⟩
    · intro d hd
      apply hNo hSep.1 (E.symm d⁻¹)
      apply C.injective
      rw [hC,E.apply_symm_apply,h.1,h.2]
      have he := hDown d hd
      change d⁻¹ • V T.right = V T.left
      change d • V T.left = V T.right at he
      rw [←he,inv_smul_smul]
    · intro H _ f g hGlue
      obtain ⟨v,hv,hUnique⟩ := marked_cuff_transport_amalgam D hSep E _ _ _
        T.edgeRight T.edgeLeft hA hB hEdge H g f (fun d => (hGlue d).symm)
      exact ⟨v,⟨hv.2,hv.1⟩,fun q hq => hUnique q ⟨hq.2,hq.1⟩⟩

/-- The original source cuff's two chamber stabilizers are transported
with their exact common physical axis. -/
theorem exists_actual_finite_wp_marked_single_cuff_transport
    {A : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem A.val n} (ρ : MarkedRepresentation P)
    {Λ : SurfaceGroup} (E : Deck A.val ≃* Deck Λ) (hE : ∀ d, ρ.val.hom d = (E d : PSL2))
    (a : PSLAxis A.val) (D : CutSides a)
    (hSimple : InjOn (projection A.val ∘ a.axis) (Ico 0 a.period)) :
    ∃ (b : PSLAxis Λ) (T : CutSides b) (ε : Bool),
      b.deck = E a.deck ∧ InjOn (projection Λ ∘ b.axis) (Ico 0 b.period) ∧
      (∀ d : Deck A.val, d ∈ FN.componentStabilizer a D.left ↔
        E d ∈ FN.componentStabilizer b (if ε then T.right else T.left)) ∧
      ∀ d : Deck A.val, d ∈ FN.componentStabilizer a D.right ↔
        E d ∈ FN.componentStabilizer b (if ε then T.left else T.right) := by
  obtain ⟨b,T,ε,hWord,hS,hL,hR,_⟩ :=
    exists_actual_finite_wp_marked_single_cuff_transport_with_presentation ρ E hE a D hSimple
  exact ⟨b,T,ε,hWord,hS,hL,hR⟩

end WP.V5.Brownian.BC.FiniteForestGeometry
