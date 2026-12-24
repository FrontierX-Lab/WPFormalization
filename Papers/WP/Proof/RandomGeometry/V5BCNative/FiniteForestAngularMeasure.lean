import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedRoot
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCoordinates.Coordinates

/-! The full finite forest angular coordinates have the original product
Jacobian before imposing the patch and child strictness restrictions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open MeasureTheory Common VertexRoot OrdinaryOffspring CyclicReroot
open WP.V5.Brownian.BC.Geometry

private def moveSlotRoot {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] :
    A × (B × C) ≃ᵐ B × (A × C) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl C)).trans
      MeasurableEquiv.prodAssoc)

private theorem moveSlotRoot_measurePreserving {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    MeasurePreserving moveSlotRoot (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ)) :=
  (measurePreserving_prodAssoc ν μ ρ).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)).comp
      ((measurePreserving_prodAssoc μ ν ρ).symm MeasurableEquiv.prodAssoc))

def assembleForestAngles (s : Shape) (t : LeafIndex s → Shape) :
    (Coordinates s × (∀ i, Coordinates (t i))) ≃ᵐ
      Coordinates (swingLeft (t (.inl ())) (graftLeafShapes s (fun i => t (.inr i)))) :=
  ((MeasurableEquiv.refl (Coordinates s)).prodCongr
    ((MeasurableEquiv.sumPiEquivProdPi (fun i : LeafIndex s => Coordinates (t i))).trans
      ((MeasurableEquiv.piUnique (π := fun i : Unit => Coordinates (t (.inl i)))).prodCongr
        (MeasurableEquiv.refl (∀ i : LeafNodeIndex s, Coordinates (t (.inr i))))))).trans
    (moveSlotRoot.trans
      (((MeasurableEquiv.refl (Coordinates (t (.inl ())))).prodCongr
        (splitGraftedLeaves s (fun i => t (.inr i))).symm).trans
      (swingCoordinates (t (.inl ())) (graftLeafShapes s (fun i => t (.inr i))))))

theorem assembleForestAngles_apply (s : Shape) (t : LeafIndex s → Shape)
    (x : Coordinates s) (y : ∀ i, Coordinates (t i)) :
    assembleForestAngles s t (x,y) =
      swingCoordinates (t (.inl ())) (graftLeafShapes s (fun i => t (.inr i)))
        (y (.inl ()),(splitGraftedLeaves s (fun i => t (.inr i))).symm (x,fun i => y (.inr i))) := rfl

theorem assembleForestAngles_measurePreserving (s : Shape) (t : LeafIndex s → Shape) :
    MeasurePreserving (assembleForestAngles s t)
      ((WP.V5.BC.angleVolume s).prod (Measure.pi (fun i => WP.V5.BC.angleVolume (t i))))
      (WP.V5.BC.angleVolume (swingLeft (t (.inl ())) (graftLeafShapes s (fun i => t (.inr i))))) := by
  let a := t (.inl ())
  let b := graftLeafShapes s (fun i => t (.inr i))
  let μ := WP.V5.BC.angleVolume s
  let ν := WP.V5.BC.angleVolume a
  let ρ := Measure.pi (fun i : LeafNodeIndex s => WP.V5.BC.angleVolume (t (.inr i)))
  have hSplit := (measurePreserving_sumPiEquivProdPi_symm
    (fun i : LeafIndex s => WP.V5.BC.angleVolume (t i))).symm
      (MeasurableEquiv.sumPiEquivProdPi (fun i : LeafIndex s => Coordinates (t i))).symm
  have hOne := measurePreserving_piUnique (fun i : Unit => WP.V5.BC.angleVolume (t (.inl i)))
  have hGraft := (measurePreserving_splitGraftedLeaves s (fun i => t (.inr i))).symm
    (splitGraftedLeaves s (fun i => t (.inr i)))
  exact (swingCoordinates_measurePreserving a b).comp
    (((MeasurePreserving.id ν).prod hGraft).comp
      ((moveSlotRoot_measurePreserving μ ν ρ).comp
        ((MeasurePreserving.id μ).prod ((hOne.prod (MeasurePreserving.id ρ)).comp hSplit))))

theorem fullForestTree_assembled_coordinates (d : FiniteForestSeed) :
    (fullForestTree d).2 = assembleForestAngles d.1.shape (fun i => (forestSlotTree d i).1)
      (d.2.1.1,fun i => (forestSlotTree d i).2) := rfl

end WP.V5.Brownian.BC.FiniteForestCoding
