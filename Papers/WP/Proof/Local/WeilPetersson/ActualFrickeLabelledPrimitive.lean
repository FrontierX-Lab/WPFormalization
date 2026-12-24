import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PeripheralLengths
import Papers.WP.Proof.Local.CoreEndsDictionary.BoundaryLabels
import Papers.WP.Proof.Geometry.ParabolicCuspConjugacy

/-! The given actual mixed labels determine distinct primitive cusp
and physical boundary classes in each original coherent native lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.Local.CoreEndsDictionary WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCusps PrimitiveAxisBridge

namespace WP.V5.Local.WeilPetersson

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : BorderedWP.MarkedRepresentation P L)
  (l : SL2Lift (Deck (BorderedWP.markedImage ρ)))

local notation "Γ" => BorderedWP.markedImage ρ
local notation "C" => CoreCover.coreDomain (Deck Γ)

/-- Exact marking on the original native group. -/
def mixedFrickeNativeDeckEquiv : Deck R.val ≃* l.group :=
  (MulEquiv.ofBijective ρ.val.hom.rangeRestrict
    ⟨fun _ _ he => ρ.property.faithful (congrArg Subtype.val he),
      ρ.val.hom.rangeRestrict_surjective⟩).trans l.equivalence.symm

private theorem nativeDeck_projects (a : Deck R.val) :
    (QuotientGroup.mk ((mixedFrickeNativeDeckEquiv ρ l a).val) : PSL2) = ρ.val.hom a := by
  rw [l.projects]
  let b : Deck Γ := ρ.val.hom.rangeRestrict a
  change (l.equivalence (l.equivalence.symm b) : PSL2) = (b : PSL2)
  exact congrArg Subtype.val (l.equivalence.apply_symm_apply b)

private theorem nativeDeck_primitive (i : Fin n) (u : l.group) (m : ℕ) (hm : 2 ≤ m) :
    u ^ m ≠ mixedFrickeNativeDeckEquiv ρ l (P.generator i) := by
  intro h
  apply (P.primitive i).2 ((mixedFrickeNativeDeckEquiv ρ l).symm u) m hm
  simpa only [map_pow,MulEquiv.symm_apply_apply] using
    congrArg (mixedFrickeNativeDeckEquiv ρ l).symm h

variable [IsCancelSMul l.group ℍ] [DiscreteTopology l.group]

/-- The actual oriented positive peripheral axis, with its exact
written primitive generator and physical length. -/
def positiveFrickeNativeAxis (i : {i : Fin n // 0 < L i}) :
    PrimitiveAxis (DeckGroup l.group) univ := by
  let γ := mixedFrickeNativeDeckEquiv ρ l (P.generator i.val)
  have hAx : IsAxial (QuotientGroup.mk γ.val : PSL2) := by
    rw [nativeDeck_projects ρ l (P.generator i.val)]
    exact ρ.property.boundary_axial i.val i.property
  let hγ := (isAxial_mk_iff γ.val).mp hAx
  refine {
    deck := deckEquiv l.group γ
    axis := hyperbolicAxis γ hγ
    isometry := isometry_hyperbolicAxis γ hγ
    period := translationLength γ.val
    period_pos := translationLength_pos γ hγ
    in_domain := fun _ => mem_univ _
    translates := ?_
    primitive := ?_
    }
  · intro t
    rw [deckEquiv_apply]
    exact hyperbolicAxis_translates γ hγ t
  · intro b m hm h
    apply nativeDeck_primitive ρ l i.val ((deckEquiv l.group).symm b) m hm
    simpa only [map_pow,MulEquiv.symm_apply_apply] using
      congrArg (deckEquiv l.group).symm h

theorem positiveFrickeNativeAxis_period (i : {i : Fin n // 0 < L i}) :
    (positiveFrickeNativeAxis ρ l i).period = L i.val := by
  change physicalLength (QuotientGroup.mk
    ((mixedFrickeNativeDeckEquiv ρ l (P.generator i.val)).val)) = L i.val
  rw [nativeDeck_projects]
  exact ρ.property.boundary_length i.val i.property

theorem positiveFrickeNativeAxis_deck (i : {i : Fin n // 0 < L i}) :
    ((axisDeckEquiv Γ l) (positiveFrickeNativeAxis ρ l i).deck : PSL2) =
      ρ.val.hom (P.generator i.val) := by
  change (l.equivalence ((deckEquiv l.group).symm
    ((deckEquiv l.group) (mixedFrickeNativeDeckEquiv ρ l (P.generator i.val)))) : PSL2) = _
  rw [MulEquiv.symm_apply_apply, ← l.projects, nativeDeck_projects]

theorem positiveFrickeNativeAxis_frontier (i : {i : Fin n // 0 < L i}) :
    range (positiveFrickeNativeAxis ρ l i).axis ⊆ frontier C := by
  let a := axisToPSL Γ l (positiveFrickeNativeAxis ρ l i)
  change range a.axis ⊆ frontier C
  rw [← axisSet_eq_range a.deck a.axis a.isometry a.period a.period_pos a.translates]
  change axisSet ((axisDeckEquiv Γ l) (positiveFrickeNativeAxis ρ l i).deck : PSL2) ⊆ _
  rw [positiveFrickeNativeAxis_deck]
  exact ρ.property.boundary_frontier i.val i.property

/-- Positive original labels specify their literal primitive classes on
the original physical core boundary. -/
def positiveFrickeBoundaryClass (i : {i : Fin n // 0 < L i}) : BoundaryPrimitiveClass l.group C := by
  refine ⟨Classes.classOf l.group (positiveFrickeNativeAxis ρ l i),?_⟩
  rw [Classes.trace_classOf]
  rintro _ ⟨z,hz,rfl⟩
  rw [← mem_preimage, preimage_frontier l.group C (core_invariant_sl Γ l)]
  exact positiveFrickeNativeAxis_frontier ρ l i hz

theorem positiveFrickeBoundaryClass_injective :
    Injective (positiveFrickeBoundaryClass ρ l) := by
  intro i j h
  apply Subtype.ext
  by_contra hne
  apply P.distinct i.val j.val hne
  have he := congrArg Subtype.val h
  change Classes.classOf l.group (positiveFrickeNativeAxis ρ l i) =
    Classes.classOf l.group (positiveFrickeNativeAxis ρ l j) at he
  let E := (deckEquiv l.group).symm.trans (mixedFrickeNativeDeckEquiv ρ l).symm
  obtain ⟨b,hb | hb⟩ := (Classes.class_eq_iff l.group _ _).mp he
  · refine ⟨E b,Or.inl ?_⟩
    have h := congrArg E hb
    change (E (positiveFrickeNativeAxis ρ l j).deck) =
      E (b * (positiveFrickeNativeAxis ρ l i).deck * b⁻¹) at h
    simpa only [E,positiveFrickeNativeAxis, MulEquiv.trans_apply, map_mul,map_inv,
      MulEquiv.symm_apply_apply] using h
  · refine ⟨E b,Or.inr ?_⟩
    have h := congrArg E hb
    change (E (positiveFrickeNativeAxis ρ l j).deck) =
      E (b * (positiveFrickeNativeAxis ρ l i).deck⁻¹ * b⁻¹) at h
    simpa only [E,positiveFrickeNativeAxis, MulEquiv.trans_apply, map_mul,map_inv,
      MulEquiv.symm_apply_apply] using h

private def zeroFrickePrimitive (i : {i : Fin n // L i = 0}) : primitiveParabolics l.group := by
  let γ := mixedFrickeNativeDeckEquiv ρ l (P.generator i.val)
  have hPar : IsParabolicPSL (ρ.val.hom (P.generator i.val)) :=
    (ρ.property.cusps (P.generator i.val)).mpr ⟨i.val,1,1,i.property,by norm_num,by simp⟩
  refine ⟨γ, ?_, ?_, nativeDeck_primitive ρ l i.val⟩
  · intro h
    apply (P.primitive i.val).1
    apply (mixedFrickeNativeDeckEquiv ρ l).injective
    exact h.trans (map_one _).symm
  · apply BorderedWP.TraceCoordinates.parabolic_abs_trace
    change IsParabolicPSL (QuotientGroup.mk
      (mixedFrickeNativeDeckEquiv ρ l (P.generator i.val)).val)
    rw [nativeDeck_projects]
    exact hPar

/-- Zero original labels specify distinct true original parabolic ends. -/
def zeroFrickeClass (i : {i : Fin n // L i = 0}) : ParabolicCuspClass l.group :=
  Quotient.mk _ (zeroFrickePrimitive ρ l i)

theorem zeroFrickeClass_injective : Injective (zeroFrickeClass ρ l) := by
  intro i j h
  apply Subtype.ext
  by_contra hne
  apply P.distinct i.val j.val hne
  let E := (mixedFrickeNativeDeckEquiv ρ l).symm
  obtain ⟨b,hb | hb⟩ := (parabolicCuspClass_eq_iff l.group
    (zeroFrickePrimitive ρ l i) (zeroFrickePrimitive ρ l j)).mp h
  · exact ⟨E b,Or.inl (by simpa only [E,zeroFrickePrimitive,map_mul,map_inv,
      MulEquiv.symm_apply_apply] using congrArg E hb)⟩
  · exact ⟨E b,Or.inr (by simpa only [E,zeroFrickePrimitive,map_mul,map_inv,
      MulEquiv.symm_apply_apply] using congrArg E hb)⟩

end WP.V5.Local.WeilPetersson
