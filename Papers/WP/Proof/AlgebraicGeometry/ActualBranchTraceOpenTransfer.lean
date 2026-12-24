import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceCommonOpen
/-! Passing genuine neighbourhoods through a common open of two affine curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function AlgebraicGeometry CategoryTheory WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K B C : Type} [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]

variable (i : B →ₐ[K] C) (v : B →ₐ[K] K) (w : C →ₐ[K] K)
    (hi : Injective i) (hf : i.toRingHom.Finite) (hw : ∀ b, w (i b) = v b)
    (h : ∀ c : C, ∃ a b : B, v a ≠ 0 ∧ i a * c = i b)

include hi hf hw h

theorem smooth_open [SmoothOfRelativeDimension 1 (Spec.algebraMap K C)] :
    SmoothAt (Spec.algebraMap K B) (rational v) := by
  obtain ⟨U,p,q,x,hp,hq,hx,_,he⟩ := common_neighbourhood i v w hi hf hw h
  refine ⟨U,p,hp,x,hx,?_⟩
  rw [he]
  exact HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension 1)
    q _ inferInstance

theorem node_open (c : NodeNeighbourhood (Spec.algebraMap K C) (rational w)) :
    Nonempty (NodeNeighbourhood (Spec.algebraMap K B) (rational v)) := by
  obtain ⟨U,p,q,x,hp,hq,hx,hy,he⟩ := common_neighbourhood i v w hi hf hw h
  rw [← hy] at c
  obtain ⟨n⟩ := nodeNeighbourhood_openImmersion _ q c
  let _ := n.curveEtale
  refine ⟨{ U := n.U
            toCurve := n.toCurve ≫ p
            toNode := n.toNode
            curveEtale := inferInstance
            nodeEtale := n.nodeEtale
            point := n.point
            curve_point := ?_
            origin_point := n.origin_point
            ground_square := ?_ }⟩
  · rw [Scheme.Hom.comp_apply,n.curve_point,hx]
  · rw [Category.assoc,he]
    exact n.ground_square

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
