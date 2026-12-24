import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalChamberJointCoordinates
import Papers.WP.Proof.Local.GenuineCutFamily.Cusp
import Papers.WP.Proof.Local.MarkedReference.Classical
import Papers.WP.Proof.Local.CoreEnds.ActualMarkedCatalog
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence

/-! Construct the actual chamber restriction from the old cofinite
reference cut and its signed native cusp and boundary catalogues. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreMarking WP.V5.Local.CoreCover
open WP.V5.Local.CoreEnds WP.V5.ReindexedCut
open WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicCusps WP.V5.Spectral.ActualCuspCountProof

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  (F : Finset (Classes.Primitive l.group)) (z : ℍ)
  (Γ : SurfaceGroup) (m : SL2Lift (Deck Γ)) (hD : pieceGroup l.group F z = m.group)

local notation "D" => pieceGroup l.group F z
local notation "q" => coherentLiftOnEqualSubgroup m D hD

include hD in
/-- The ambient inclusion comes from the same actual matrix of the
original finite-cut component. -/
theorem original_finite_cut_deck_inclusion : Deck Γ ≤ Deck R.val := by
  intro b hb
  let d : Deck Γ := ⟨b,hb⟩
  let A := (q).equivalence.symm d
  let i : l.group := ⟨A.val,pieceGroup_le l.group F z A.property⟩
  have h : (l.equivalence i : PSL2) = (d : PSL2) := by
    rw [← l.projects,show i.val = A.val from rfl,(q).projects,MulEquiv.apply_symm_apply]
  change (d : PSL2) ∈ Deck R.val
  rw [← h]
  exact (l.equivalence i).property

variable [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (hz : z ∈ cutOpen l.group F)
  {n a : ℕ} (P₀ : PeripheralSystem R.val n) (Q : PeripheralSystem Γ a)

local instance cutRealDiscrete : DiscreteTopology (q).group :=
  SubgroupLoops.discrete_of_le D l.group (pieceGroup_le l.group F z)
local instance cutRealFree : IsCancelSMul (q).group ℍ :=
  SubgroupLoops.free_of_le D l.group (pieceGroup_le l.group F z)

/-- Each original chamber cusp has its exact original ambient marked
label, via promotion of its own primitive matrix class. -/
def original_chamber_ambient_cusp_label : Fin a → Fin n :=
  fun j => (peripheralCuspClassEquiv R.val l P₀).symm
    (finiteCutCuspClassMap l.group F z hz (peripheralCuspClass Γ (q) Q j))

theorem original_chamber_ambient_cusp_label_injective :
    Injective (original_chamber_ambient_cusp_label R l F z Γ m hD hz P₀ Q) :=
  (peripheralCuspClassEquiv R.val l P₀).symm.injective.comp
    ((finiteCutCuspClassMap_injective l.group F z hz).comp
      (peripheralCuspClass_injective Γ (q) Q))

theorem original_chamber_ambient_cusp_conjugacy (j : Fin a) :
    pslConjugateOrInverse
      (Subgroup.inclusion (original_finite_cut_deck_inclusion R l F z Γ m hD) (Q.generator j))
      (P₀.generator (original_chamber_ambient_cusp_label R l F z Γ m hD hz P₀ Q j)) := by
  let j' := original_chamber_ambient_cusp_label R l F z Γ m hD hz P₀ Q j
  let A := peripheralPrimitive Γ (q) Q j
  let B := promotePieceParabolic l.group F z hz A
  let C := peripheralPrimitive R.val l P₀ j'
  have hClass : (Quotient.mk (parabolicCuspSetoid l.group) B : ParabolicCuspClass l.group) =
      Quotient.mk (parabolicCuspSetoid l.group) C := by
    change finiteCutCuspClassMap l.group F z hz (peripheralCuspClass Γ (q) Q j) =
      peripheralCuspClassEquiv R.val l P₀ j'
    exact ((peripheralCuspClassEquiv R.val l P₀).apply_symm_apply _).symm
  have hB : l.equivalence B.val =
      Subgroup.inclusion (original_finite_cut_deck_inclusion R l F z Γ m hD) (Q.generator j) := by
    apply Subtype.ext
    change (l.equivalence B.val : PSL2) = (Q.generator j : PSL2)
    rw [← l.projects, show B.val.val = A.val.val from rfl,
      (q).projects,show (q).equivalence A.val = Q.generator j from peripheralLift_project Γ (q) Q j]
  have hC : l.equivalence C.val = P₀.generator j' := peripheralLift_project R.val l P₀ j'
  obtain ⟨d,hd | hd⟩ := (parabolicCuspClass_eq_iff l.group B C).mp hClass
  · exact ⟨l.equivalence d,Or.inl (by simpa only [map_mul,map_inv,hB,hC] using congrArg l.equivalence hd)⟩
  · exact ⟨l.equivalence d,Or.inr (by simpa only [map_mul,map_inv,hB,hC] using congrArg l.equivalence hd)⟩

variable (hArea : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
  (hs : ∀ c ∈ F, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (hCore : pieceDomain l.group F z = coreDomain (Deck Γ))

include hCore in
/-- The actual finite-cut chamber with its fixed reference and all native
physical labels admits the literal restriction for every global mixed point. -/
theorem original_finite_cut_chamber_restricts_to_actual_mixed_slice
    {S : CofiniteSurfaceGroup} {k g : ℕ} (P : PeripheralSystem S.val (a+k))
    (B : BoundarySystem Γ k) (pants : ReferencePants S P g)
    (hg : OriginalBD.geometricGenus l.group F z hz hArea hs hd = g) :
    let hSub := original_finite_cut_deck_inclusion R l F z Γ m hD
    let label := original_chamber_ambient_cusp_label R l F z Γ m hD hz P₀ Q
    ∃ M : CoreMarking S Γ P Q B,
      (∀ j, pslConjugateOrInverse (P₀.generator (label j))
        (markedChamberDeckEmbedding M hSub (P.generator (Fin.castAdd k j)))) ∧
      ∀ (L : Fin n → ℝ) (rho : BorderedWP.MarkedRepresentation P₀ L),
        BorderedWP.MixedAdmissible P (actualMarkedChamberLengths M hSub rho label)
          (restrictMarkedHolonomy (markedChamberDeckEmbedding M hSub) rho.val) := by
  let hSub := original_finite_cut_deck_inclusion R l F z Γ m hD
  let label := original_chamber_ambient_cusp_label R l F z Γ m hD hz P₀ Q
  obtain ⟨M⟩ := WP.V5.Local.MarkedReference.Classical.fixed_reference_marking Γ m l.group hArea
    F hs hd z hz hD hCore Q B S P pants hg
  have hL (j : Fin a) : pslConjugateOrInverse (P₀.generator (label j))
      (markedChamberDeckEmbedding M hSub (P.generator (Fin.castAdd k j))) :=
    pslConjugate_symm (pslConjugate_trans (pslConjugate_inclusion hSub (M.cusp_labels j))
      (original_chamber_ambient_cusp_conjugacy R l F z Γ m hD hz P₀ Q j))
  have hN : (interior (coreDomain (Deck Γ))).Nonempty :=
    hCore ▸ pieceDomain_interior_nonempty l.group F z hz
  exact ⟨M,hL,fun _ rho => actual_markedChamber_restriction_mixedAdmissible M hSub rho label hL hN⟩

universe u v w
open WP WP.External WP.External.HyperbolicPacking WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CuspLabels WP.V5.CutComponentFamily

include hCore in
/-- The actual four-ended chamber of the original finite cut has the
literal joint source at type (0,4), including its signed original labels
and exact physical lengths across the whole fixed external face. -/
theorem original_four_ended_chamber_joint_coordinates
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {SB : SourceBundle A hc}
    {W : ClassicalWPSource SB} (J : ClassicalBorderedSlices W)
    (st : Stable 0 4) {k : ℕ} (B : BoundarySystem Γ k) (e : Fin (a+k) ≃ Fin 4)
    (hg : OriginalBD.geometricGenus l.group F z hz hArea hs hd = 0)
    (Z : Set (Fin n)) :
    let hSub := original_finite_cut_deck_inclusion R l F z Γ m hD
    let label := original_chamber_ambient_cusp_label R l F z Γ m hD hz P₀ Q
    let P := (W.typeData 0 4 st).referencePeripheral
    let S := (W.typeData 0 4 st).reference
    ∃ (M : CoreMarking S Γ (reindexPeripheral P e) Q B)
      (hLabel : ∀ i, pslConjugateOrInverse (P₀.generator (label i))
        (markedChamberDeckEmbedding M hSub ((reindexPeripheral P e).generator (Fin.castAdd k i))))
      (hNonempty : (interior (coreDomain (Deck Γ))).Nonempty),
      Measurable (originalChamberJointCoordinates J st e M hSub hNonempty label hLabel (Z := Z)) ∧
        ∀ (rho : TotalRepresentation P₀ Z) (i : Fin 4),
          ((originalChamberJointCoordinates J st e M hSub hNonempty label hLabel
            (Quot.mk _ rho)).1).val i =
            actualMarkedChamberLengths M hSub
              (⟨rho.val.2,rho.property⟩ : BorderedWP.MarkedRepresentation P₀ rho.val.1.val)
              label (e.symm i) := by
  let P := (W.typeData 0 4 st).referencePeripheral
  let P' := reindexPeripheral P e
  let hSub := original_finite_cut_deck_inclusion R l F z Γ m hD
  let label := original_chamber_ambient_cusp_label R l F z Γ m hD hz P₀ Q
  have hN : (interior (coreDomain (Deck Γ))).Nonempty :=
    hCore ▸ pieceDomain_interior_nonempty l.group F z hz
  obtain ⟨M,hLabel,_⟩ := original_finite_cut_chamber_restricts_to_actual_mixed_slice
    R l F z Γ m hD hz P₀ Q hArea hs hd hCore P' B
    (reindexReferencePants P e (W.typeData 0 4 st).pants) hg
  exact ⟨M,hLabel,hN,measurable_originalChamberJointCoordinates J st e M hSub hN label hLabel,
    originalChamberJointCoordinates_lengths J st e M hSub hN label hLabel⟩

#print axioms original_four_ended_chamber_joint_coordinates
#print axioms original_finite_cut_deck_inclusion
#print axioms original_chamber_ambient_cusp_label_injective
#print axioms original_chamber_ambient_cusp_conjugacy
#print axioms original_finite_cut_chamber_restricts_to_actual_mixed_slice

end WP.V5.BoundaryRelabelProposal
