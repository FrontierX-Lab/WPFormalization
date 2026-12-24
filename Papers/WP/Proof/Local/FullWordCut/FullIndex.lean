import Papers.WP.Proof.Local.FullWordCut.AnnularClasses

/-! The actual geometric cutting set now includes the isolated simple
annular geodesics as well as every nonannular supporting boundary. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.FullWordCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

def fullCutClasses : Finset B.curves.Primitive :=
  allBoundaryClasses B hc h W D P ∪ annularClasses B hc h W D

def fullCutClass (i : Fin (fullCutClasses B hc h W D P).card) : B.curves.Primitive :=
  ((fullCutClasses B hc h W D P).equivFin.symm i).val

def fullCutIndex (γ : B.curves.Primitive) (hγ : γ ∈ fullCutClasses B hc h W D P) :
    Fin (fullCutClasses B hc h W D P).card :=
  (fullCutClasses B hc h W D P).equivFin ⟨γ, hγ⟩

@[simp] theorem fullCutClass_index (γ : B.curves.Primitive) (hγ : γ ∈ fullCutClasses B hc h W D P) :
    fullCutClass B hc h W D P (fullCutIndex B hc h W D P γ hγ) = γ := by
  unfold fullCutClass fullCutIndex
  rw [Equiv.symm_apply_apply]

theorem fullCutClass_mem (i : Fin (fullCutClasses B hc h W D P).card) :
    fullCutClass B hc h W D P i ∈ fullCutClasses B hc h W D P :=
  ((fullCutClasses B hc h W D P).equivFin.symm i).property

def fullCutAxes : Fin (fullCutClasses B hc h W D P).card → PSLAxis (sourceGroup B.surface h) :=
  fun i => sourceCurveAxis B.surface B.curves h (fullCutClass B hc h W D P i)

@[simp] theorem fullCutAxes_index (γ : B.curves.Primitive) (hγ : γ ∈ fullCutClasses B hc h W D P) :
    fullCutAxes B hc h W D P (fullCutIndex B hc h W D P γ hγ) = sourceCurveAxis B.surface B.curves h γ := by
  unfold fullCutAxes
  rw [fullCutClass_index]

theorem fullCutClass_injective : Function.Injective (fullCutClass B hc h W D P) := by
  intro i j he
  apply (fullCutClasses B hc h W D P).equivFin.symm.injective
  exact Subtype.ext he

/-- Individual simplicity, with cross-support disjointness still pending. -/
theorem fullCutClass_simple (i : Fin (fullCutClasses B hc h W D P).card) :
    SimpleTrace B (fullCutClass B hc h W D P i) := by
  rcases Finset.mem_union.mp (fullCutClass_mem B hc h W D P i) with hb | ha
  · have hh := allBoundaryClass_simple B hc h W D P
      ((allBoundaryClasses B hc h W D P).equivFin ⟨_, hb⟩)
    simpa [allBoundaryClass] using hh
  · exact annularClass_simple B hc h W D _ ha

end WP.V5.Local.FullWordCut
