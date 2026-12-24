import Papers.WP.Proof.Local.CutEdgeReindex.Objects

/-! Full admissible orientation vectors, not a suppressed loop count.
The full-orbifold coefficient is unchanged under actual ordered edge labels. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ENNReal
namespace WP.V5.CutEdgeReindex
open WP.External
variable {n r s:ℕ}(D:MulticurveCutData n r)(e:Fin s≃Fin r)

/-- Complete admissible flip vectors correspond in BOTH directions. -/
def preservingFlipEquiv :
    {b:Fin s→Bool //(edgePullback D e).FlipPreserves b}≃
      {b:Fin r→Bool //D.FlipPreserves b} where
  toFun b:=⟨b.val∘e.symm,by
    obtain ⟨v,hg,hc,he⟩:=b.property
    refine ⟨v,hg,hc,?_⟩
    intro i j
    have h:=he (e.symm i) j
    simpa only [edgePullback,Equiv.apply_symm_apply,Function.comp_apply] using h⟩
  invFun b:=⟨b.val∘e,by
    obtain ⟨v,hg,hc,he⟩:=b.property
    refine ⟨v,hg,hc,?_⟩
    intro i j
    exact he (e i) j⟩
  left_inv b:=by
    apply Subtype.ext
    funext i
    exact congrArg b.val (e.symm_apply_apply i)
  right_inv b:=by
    apply Subtype.ext
    funext i
    exact congrArg b.val (e.apply_symm_apply i)

theorem orientation_index_eq :
    (edgePullback D e).orientationStabilizerIndex=D.orientationStabilizerIndex :=
  Nat.card_congr (preservingFlipEquiv D e)

/-- The full-G coefficient has only the inverse orientation index; its
value is preserved without inserting a separate one-handle factor. -/
theorem full_orbifold_coefficient_eq :
    ((edgePullback D e).orientationStabilizerIndex:ℝ≥0∞)⁻¹=
      (D.orientationStabilizerIndex:ℝ≥0∞)⁻¹ :=by rw [orientation_index_eq]

/-- A genuine complete descriptor isomorphism transports with all edge
labels and both sides. This is not an ambient-orbit membership assertion. -/
def pullbackIsomorphism {E:MulticurveCutData n r}(I:D.Isomorphism E) :
    (edgePullback D e).Isomorphism (edgePullback E e) where
  vertexEquiv:=I.vertexEquiv
  flip:=I.flip∘e
  genus_eq:=I.genus_eq
  cusp_eq:=I.cusp_eq
  edge_eq i j:=I.edge_eq (e i) j

end WP.V5.CutEdgeReindex
