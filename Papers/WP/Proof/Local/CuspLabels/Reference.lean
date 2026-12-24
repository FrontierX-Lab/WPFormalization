import Papers.WP.Proof.Local.CuspLabels.Reindex
import Papers.WP.Proof.Local.SupportCosets.Orbit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CuspLabels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CosetUnfolding WP.V5.Local.FN
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.V5.Local.FilledComponent WP.V5.Local.SupportCosets
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
  {n : ℕ} (P : PeripheralSystem (sourceGroup B.surface h) n)

/-- The ORIGINAL cusp labels that genuinely have a simultaneous conjugate in
the literal reference stabilizer. This definition uses no admitted geometry. -/
def ReferenceCuspLabel (s : SupportCluster B hc h W D) :=
  {j : Fin n // ∃ g : Deck (sourceGroup B.surface h), g*(P.generator j)*g⁻¹ ∈ referenceStabilizer B hc h W D SP s}

instance referenceCuspLabel_finite (s : SupportCluster B hc h W D) :
    Finite (ReferenceCuspLabel B hc h W D SP P s) := by
  unfold ReferenceCuspLabel
  infer_instance

def referenceCuspCount (s : SupportCluster B hc h W D) : ℕ :=
  Nat.card (ReferenceCuspLabel B hc h W D SP P s)

def referenceCuspIndex (s : SupportCluster B hc h W D) :
    Fin (referenceCuspCount B hc h W D SP P s) ≃ ReferenceCuspLabel B hc h W D SP P s := by
  let _ : Fintype (ReferenceCuspLabel B hc h W D SP P s) := Fintype.ofFinite _
  exact (Fintype.equivFinOfCardEq (by exact Nat.card_eq_fintype_card.symm)).symm

/-- A COMPLETE actual peripheral system of the same reference subgroup,
with every label witnessed by its ORIGINAL actual ambient cusp generator.
There is no externally supplied carrier/cusp-allocation conclusion. -/
theorem exists_reference_peripheral (s : SupportCluster B hc h W D) :
    ∃ Q : PeripheralSystem
      (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
      (referenceCuspCount B hc h W D SP P s),
      ∀ i, ∃ g : Deck (sourceGroup B.surface h), (Q.generator i : PSL2) =
        (g : PSL2)*(P.generator (referenceCuspIndex B hc h W D SP P s i).val : PSL2)*(g : PSL2)⁻¹ := by
  have hCut := liftedInterior_subset_cutOpen B hc h W D SP s (referencePoint_mem B hc h W D SP s)
  let c := cutReferenceVertex B hc h W D SP s hCut
  have hS := referenceStabilizer_eq_cut B hc h W D SP s hCut
  change referenceStabilizer B hc h W D SP s = componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h W D SP) c at hS
  let E : ReferenceCuspLabel B hc h W D SP P s ≃
      CuspLabel (sourceGroup B.surface h) (fullCutAxes B hc h W D SP) P c :=
    { toFun := fun j => ⟨j.val,(label_assigned_iff _ _ P
        (WP.V5.Local.CutSimplicity.fullCut_isSimple B hc h W D SP) c j.val).mpr (by simpa only [← hS] using j.property)⟩
      invFun := fun j => ⟨j.val,by
        have hj := (label_assigned_iff _ _ P
          (WP.V5.Local.CutSimplicity.fullCut_isSimple B hc h W D SP) c j.val).mp j.property
        simpa only [← hS] using hj⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  let e := (referenceCuspIndex B hc h W D SP P s).trans
    (E.trans (cuspIndex (sourceGroup B.surface h) (fullCutAxes B hc h W D SP) P c).symm)
  have hExists := exists_component_peripheral (sourceGroup B.surface h) (fullCutAxes B hc h W D SP)
    (WP.V5.Local.CutSimplicity.fullCut_isSimple B hc h W D SP) P c
  rw [← hS] at hExists
  obtain ⟨Q,hQ⟩ := hExists
  refine ⟨reindexPeripheral Q e,?_⟩
  intro i
  obtain ⟨g,hg⟩ := hQ (e i)
  refine ⟨g,?_⟩
  have he : (cuspIndex (sourceGroup B.surface h) (fullCutAxes B hc h W D SP) P c (e i)).val =
      (referenceCuspIndex B hc h W D SP P s i).val := by
    dsimp only [e,Equiv.trans_apply]
    rw [Equiv.apply_symm_apply]
    rfl
  change (Q.generator (e i) : PSL2) = _
  rw [← he]
  exact hg

end WP.V5.Local.CuspLabels
