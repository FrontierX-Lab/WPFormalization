import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberJointReadout

/-! A child coordinate readout lifts to the exact original labelled
restriction of the ambient holonomy, including its physical boundary vector. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.V5.CutComponentFamily

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  {W₀ : ClassicalWPSource SB} (J : ClassicalBorderedSlices W₀)
  {R : CofiniteSurfaceGroup} {Γ : SurfaceGroup} {a k n g m : ℕ}
  (hs : Stable g m) (e : Fin (a+k) ≃ Fin m)
  {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
  (M : CoreMarking (W₀.typeData g m hs).reference Γ
    (reindexPeripheral (W₀.typeData g m hs).referencePeripheral e) Q B)
  (hSub : Deck Γ ≤ Deck R.val) (hN : (interior (coreDomain (Deck Γ))).Nonempty)
  {P₀ : PeripheralSystem R.val n} {Z : Set (Fin n)}
  (label : Fin a → Fin n)
  (hLabel : ∀ j, pslConjugateOrInverse (P₀.generator (label j))
    (markedChamberDeckEmbedding M hSub
      ((reindexPeripheral (W₀.typeData g m hs).referencePeripheral e).generator (Fin.castAdd k j))))

local notation "S" => W₀.typeData g m hs
local notation "P" => (S).referencePeripheral
local notation "Z'" => e.symm ⁻¹' chamberLengthFaceZeros (k := k) Z label

/-- The original marked child coordinates are exactly the coordinates
of the literal restriction of the same ambient holonomy. -/
theorem original_chamber_joint_representation_readout
    (rho : TotalRepresentation P₀ Z) (L : LengthFace m Z')
    (hL : L.val ∘ e = actualMarkedChamberLengths M hSub
      (⟨rho.val.2,rho.property⟩ : BorderedWP.MarkedRepresentation P₀ rho.val.1.val) label) :
    ∃ ρ : BorderedWP.MarkedRepresentation P L.val,
      ρ.val = restrictMarkedHolonomy (markedChamberDeckEmbedding M hSub) rho.val.2 ∧
      ((J.typeSource _ _ hs).family.coordinates L.val L.nonnegative).chart
          (BorderedWP.toMarkedClass ρ) =
        (originalChamberJointCoordinates J hs e M hSub hN label hLabel (Quot.mk _ rho)).2 := by
  let r : BorderedWP.MarkedRepresentation P₀ rho.val.1.val := ⟨rho.val.2,rho.property⟩
  let σ := restrictMarkedHolonomy (markedChamberDeckEmbedding M hSub) rho.val.2
  have hAd := actual_markedChamber_restriction_mixedAdmissible M hSub r label hLabel hN
  let ρ : BorderedWP.MarkedRepresentation P L.val :=
    ⟨σ,unindexMixedAdmissible P e L.val σ (hL.symm ▸ hAd)⟩
  have hEq : unindexTotalMarkedClass P e (restrictChamberTotalMarkedClass M hSub hN label hLabel (Quot.mk _ rho)) =
      markedSlice P L (BorderedWP.toMarkedClass ρ) := by
    apply Quot.sound
    constructor
    · apply Subtype.ext
      funext i
      change actualMarkedChamberLengths M hSub r label (e.symm i) = L.val i
      have h := congrFun hL (e.symm i)
      change L.val (e (e.symm i)) = _ at h
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    · refine ⟨1,fun j => ?_⟩
      change σ.hom j = (1 : PSL2)⁻¹ * σ.hom j * 1
      simp
  refine ⟨ρ,rfl,?_⟩
  unfold originalChamberJointCoordinates
  change _ = ((J.joint _ _ hs _).chart
    (unindexTotalMarkedClass P e (restrictChamberTotalMarkedClass M hSub hN label hLabel (Quot.mk _ rho)))).2
  rw [hEq,(J.joint _ _ hs _).chart_slice]

end WP.V5.GenuineChildCut
