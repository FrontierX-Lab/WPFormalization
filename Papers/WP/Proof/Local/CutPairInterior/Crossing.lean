import Papers.WP.Proof.Local.CutPairInterior.NativeAxis
import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorArea
import Papers.WP.Proof.Local.ConformalWitness.ActualCrossing.CrossingTransport

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CutPairInterior
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.V5.Local.ConformalWitness.ActualCrossing

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]

/-- The actual whole component inclusion, restricted to its true open
interior, is an open embedding into the original ambient quotient. -/
theorem component_inclusion_openEmbedding
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) :
    IsOpenEmbedding (fun p : componentOrbitImage Delta F z => ambientMap Delta F z p.val) := by
  exact (ambientComponentImage_open Delta F z).isOpenEmbedding_subtypeVal.comp
    (componentOrbitHomeomorph Delta F z).isOpenEmbedding

/-- Local transversality pulls back to the same component through its genuine
open inclusion. The two source trace sets and their complete image identities
are normal set data; no topological/metric identification is assumed. -/
theorem crossAt_component_of_images
    (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (C D : Set (OrbitSurface (pieceGroup Delta F z)))
    (hC : C ⊆ componentOrbitImage Delta F z) (hD : D ⊆ componentOrbitImage Delta F z)
    (p : OrbitSurface (pieceGroup Delta F z)) (hp : p∈componentOrbitImage Delta F z)
    (hcross : CrossAt (ambientMap Delta F z '' C) (ambientMap Delta F z '' D)
      (ambientMap Delta F z p)) : CrossAt C D p := by
  let U := componentOrbitImage Delta F z
  let f : U → OrbitSurface Delta := fun x=>ambientMap Delta F z x.val
  let i : U → OrbitSurface (pieceGroup Delta F z) := Subtype.val
  let q : U := ⟨p,hp⟩
  have hf : IsOpenEmbedding f:=component_inclusion_openEmbedding Delta F z
  have hi : IsOpenEmbedding i:=(componentOrbitImage_open Delta F z).isOpenEmbedding_subtypeVal
  have hpre (A : Set (OrbitSurface (pieceGroup Delta F z))) (hA : A⊆U) :
      i '' (f ⁻¹' (ambientMap Delta F z '' A))=A := by
    ext x
    constructor
    · rintro ⟨y,⟨a,ha,he⟩,rfl⟩
      have hh : (⟨a,hA ha⟩ : U)=y:=hf.injective he
      simpa only [←hh] using ha
    · intro hx
      exact ⟨⟨x,hA hx⟩,⟨x,hx,rfl⟩,rfl⟩
  have ht:=crossAt_preimage_openEmbedding f hf _ _ q hcross
  have ht':=crossAt_openEmbedding i hi _ _ q ht
  simpa only [hpre C hC,hpre D hD] using ht'

/-- The complete singleton intersection pulls back as well. Every point is
in the true component, so self-paired physical boundary germs cannot create
additional intrinsic intersections. -/
theorem singleton_intersection_component_of_images
    (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (C D : Set (OrbitSurface (pieceGroup Delta F z)))
    (hC : C ⊆ componentOrbitImage Delta F z)
    (p : OrbitSurface (pieceGroup Delta F z)) (hpC : p∈C) (hpD : p∈D)
    (hint : ambientMap Delta F z '' C ∩ ambientMap Delta F z '' D=
      {ambientMap Delta F z p}) : C ∩ D={p} := by
  ext x
  constructor
  · intro hx
    have he : ambientMap Delta F z x=ambientMap Delta F z p:=
      hint.subset ⟨⟨x,hx.1,rfl⟩,⟨x,hx.2,rfl⟩⟩
    exact congrArg Subtype.val ((component_inclusion_openEmbedding Delta F z).injective
      (show (fun q : componentOrbitImage Delta F z=>ambientMap Delta F z q.val) ⟨x,hC hx.1⟩=
        (fun q : componentOrbitImage Delta F z=>ambientMap Delta F z q.val) ⟨p,hC hpC⟩ from he))
  · rintro rfl
    exact ⟨hpC,hpD⟩

end WP.V5.Local.CutPairInterior
