import Papers.WP.Proof.Local.DisjointCarriers.PrescribedWPChildFibreOriginalChildren
import Papers.WP.Proof.Local.DisjointCarriers.ExactFilledJointCut
import Papers.WP.Proof.Spectral.Huang.UnmarkedOrbital.Native

/-! The prescribed filled primitives themselves are carried to the two
original children and give the two normalized carriers in the physical
regluing. Their entire repetition weights travel with their lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators Classical

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.External.PantsCluster
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.ReindexedCut
open WP.V5.Stage1.PrimitiveCarrier WP.V5.Spectral.NativeCoreConjugacyProof
open WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.FinitePrimitive WP.V5.CarrierRootedCut WP.V5.CarrierCut
open WP.V5.UnmarkedOrbital WP.V5.NSSecond WP.Geometry.HyperbolicCusps

private theorem subgroup_map_conj_comp (K : Subgroup PSL2) (C T : PSL2) :
    (K.map (MulAut.conj C).toMonoidHom).map (MulAut.conj T).toMonoidHom =
      K.map (MulAut.conj (T * C)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext g
  change T * (C * g * C⁻¹) * T⁻¹ = (T * C) * g * (T * C)⁻¹
  group

private theorem subgroup_map_conj_one (K : Subgroup PSL2) :
    K.map (MulAut.conj (1 : PSL2)).toMonoidHom = K := by
  ext g
  change (∃ x ∈ K, (1 : PSL2) * x * 1⁻¹ = g) ↔ g ∈ K
  simp

/-- A labelled bordered moduli point fixes the image subgroup up to an
oriented conjugacy. The full unmarked quotient performs the original
geometric re-markings, each of which is a surjective change of domain. -/
theorem marked_image_conjugate_of_same_bordered_moduli
    {R : CofiniteSurfaceGroup} {k : ℕ} {P : PeripheralSystem R.val k}
    {L : Fin k → ℝ} (ρ σ : BorderedWP.MarkedRepresentation P L)
    (h : BorderedWP.toModuli ρ = BorderedWP.toModuli σ) :
    ∃ C : PSL2, (Deck (BorderedWP.markedImage ρ)).map (MulAut.conj C).toMonoidHom =
      Deck (BorderedWP.markedImage σ) := by
  have hOrbit : Relation.EqvGen BorderedWP.MarkingOrbit ρ σ := Quot.eqvGen_exact h
  clear h
  induction hOrbit with
  | rel a b hMark =>
    obtain ⟨j,_hj,C,hC⟩ := hMark
    refine ⟨C⁻¹,?_⟩
    ext q
    change (∃ g ∈ a.val.hom.range, C⁻¹ * g * (C⁻¹)⁻¹ = q) ↔ q ∈ b.val.hom.range
    rw [inv_inv]
    constructor
    · rintro ⟨_,⟨x,rfl⟩,hx⟩
      refine ⟨j.symm x,?_⟩
      rw [hC,j.apply_symm_apply]
      exact hx
    · rintro ⟨x,rfl⟩
      exact ⟨a.val.hom (j x),⟨j x,rfl⟩,(hC x).symm⟩
  | refl a => exact ⟨1,subgroup_map_conj_one _⟩
  | symm a b _ ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨C⁻¹,?_⟩
    rw [← hC,subgroup_map_conj_comp,inv_mul_cancel,subgroup_map_conj_one]
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨C,hC⟩ := ih₁
    obtain ⟨T,hT⟩ := ih₂
    refine ⟨T*C,?_⟩
    rw [← subgroup_map_conj_comp,hC,hT]

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {S : SourceBundle A hc} (W₀ : ClassicalWPSource S) (Slices : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (D : MulticurveCutData n r) (st : ∀ i, Stable (D.genus i) (D.boundaryCount i))
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (W : ℝ)

/-- The full WP child readout transports prescribed filling primitives by
an actual measure-preserving isometry of their original bordered models. -/
theorem actual_reindexed_piece_filling_isometry
    (p : ActualPoint A hc β D W)
    (a : (actualDescriptor A hc β D W p).Isomorphism D)
    (c : Fin (actualDescriptor A hc β D W p).components)
    (ρ : ∀ i, PieceRepresentation W₀ D st (actualLengths A hc β D W p).val i)
    (hID : ReindexedPieceIdentification A hc β D W W₀ Slices st p a c
      ((Slices.typeSource _ _ (st (a.vertexEquiv c))).toOriginal _
        (cutLengthFace D (actualLengths A hc β D W p) (a.vertexEquiv c)).nonnegative
        (BorderedWP.toModuli (ρ (a.vertexEquiv c)))))
    (i : Fin D.components) (hi : a.vertexEquiv c = i)
    (B : BorderedGeometry.{u,w}) (R : BoundaryRealization B)
    (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage (ρ i))) :
    let Q := actualPiece A hc β D W p c
    ∃ I : PantsIsometry B Q.model,
      MeasurePreserving I.point B.surface.area Q.model.surface.area ∧
      (∀ γ, FullFilling B R γ ↔ FullFilling Q.model Q.boundary (I.primitive γ)) := by
  subst i
  obtain ⟨σ,Ccut,hVal,_hGenus,_hBoundary,_hCusps⟩ := hID
  let j := a.vertexEquiv c
  let Q := actualPiece A hc β D W p c
  have hClass : BorderedWP.toModuli (ρ j) = BorderedWP.toModuli σ :=
    ((Slices.typeSource _ _ (st j)).toOriginal _
      (cutLengthFace D (actualLengths A hc β D W p) j).nonnegative).injective hVal.symm
  obtain ⟨T,hT⟩ := marked_image_conjugate_of_same_bordered_moduli (ρ j) σ hClass
  let I : PantsIsometry B Q.model := nativeMarkedIsometry C Ccut T hT
  have hBoundary : I.point '' intrinsicBoundary B = intrinsicBoundary Q.model :=
    native_intrinsicBoundary C Ccut T hT
  exact ⟨I,nativePoint_measurePreserving C Ccut T hT,
    fullFilling_iff_boundary R Q.boundary I hBoundary⟩

/-- Sewing the original bordered WP components recovers the two prescribed
filled primitive classes on exactly the corresponding cut children. The
area isometries keep their filling property, physical lengths and every
Huang repetition weight, and the original metric regluing then gives
their normalized carrier interiors and disjoint traces. -/
theorem actual_prescribed_filled_pair_regluing
    (hg : Stable g n) (hLabels : SourceLabelsAgree A hc β W₀ hg)
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ i, D.genus i) + r + 1 = g + D.components)
    (x : PositiveLengths r) (hW : ∀ e, x.val e ≤ W) (_τ : Fin r → ℝ)
    (ρ : ∀ i, PieceRepresentation W₀ D st x.val i)
    (roots : Fin 2 ↪ Fin D.components)
    (B : Fin 2 → BorderedGeometry.{u,w}) (R : ∀ j, BoundaryRealization (B j))
    (C : ∀ j, CoreCoordinateRealization (B j).surface (BorderedWP.markedImage (ρ (roots j))))
    (α : ∀ j, (B j).curves.Primitive) (hFill : ∀ j, FullFilling (B j) (R j) (α j)) :
    let Y : PieceTuple (G := G) D x.val := fun i =>
      (Slices.typeSource _ _ (st i)).toOriginal _ (cutLengthFace D x i).nonnegative
        (BorderedWP.toModuli (ρ i))
    ∃ (p : ActualPoint A hc β D W) (a : (actualDescriptor A hc β D W p).Isomorphism D)
      (hx : actualLengths A hc β D W p = x),
      (∀ c, ReindexedPieceIdentification A hc β D W W₀ Slices st p a c
        ((hx.symm ▸ Y) (a.vertexEquiv c))) ∧
      let c (j : Fin 2) := a.vertexEquiv.symm (roots j)
      let Q (j : Fin 2) := actualPiece A hc β D W p (c j)
      ∃ I : ∀ j, PantsIsometry (B j) (Q j).model,
        (∀ j, MeasurePreserving (I j).point (B j).surface.area (Q j).model.surface.area) ∧
        (∀ j γ, FullFilling (B j) (R j) γ ↔
          FullFilling (Q j).model (Q j).boundary ((I j).primitive γ)) ∧
        (∀ j f T, primitiveWeight (Q j).model f T ((I j).primitive (α j)) =
          primitiveWeight (B j) f T (α j)) ∧
        let S := A.model g n p.1
        let hc' := hc g n p.1
        let l := chosenSourceLift S.surface
        let κ := nativeTuple S hc' l p.2.val
        let hi := nativeTuple_injective S hc' l p.2.val
        let hs := nativeTuple_simple S hc' l p.2.val
        let hd := nativeTuple_disjoint S hc' l p.2.val
        let E := actualCutRegluingIsometry S hc' l (β p.1) κ hi hs hd
        let γ (j : Fin 2) := (Q j).primitiveProjection ((I j).primitive (α j))
        (∀ j f T, primitiveWeight S f T (γ j) = primitiveWeight (B j) f T (α j)) ∧
        ∃ hγ : ∀ j, ¬ SimpleTrace S (γ j),
          (∀ j, E '' (actualRegluedPiecePoint S hc' l (β p.1) κ hi hs hd (c j) ''
            intrinsicInterior (Q j).model) = (nonsimpleCarrierImage S hc' l (γ j) (hγ j)).val) ∧
          Disjoint (S.curves.trace (γ 0)) (S.curves.trace (γ 1)) ∧
          let SP := originalSupportingPieces S hc' l
          let Y := nonsimpleCarrierImage S hc' l (γ 0) (hγ 0)
          let Z := nonsimpleCarrierImage S hc' l (γ 1) (hγ 1)
          let U := boundaryCatalogue S (normalizedPiece S hc' l SP Y)
          let V := boundaryCatalogue S (normalizedPiece S hc' l SP Z)
          (U ∪ V = Finset.univ.image (sourceCurve S hc' l κ) ↔
            ∀ e, ∃ b : Fin 2, D.edgeVertex (e,b) = roots 0 ∨ D.edgeVertex (e,b) = roots 1) := by
  intro Y
  obtain ⟨root,_⟩ := hConn.1
  obtain ⟨p,a,hx,hID⟩ := exists_original_wp_window_with_reindexed_children_of_original_children
    A hc W₀ Slices D st hg β hLabels hConn hEuler root x _τ W hW Y
  subst x
  let c (j : Fin 2) := a.vertexEquiv.symm (roots j)
  let Q (j : Fin 2) := actualPiece A hc β D W p (c j)
  have hAt (j : Fin 2) : a.vertexEquiv (c j) = roots j := a.vertexEquiv.apply_symm_apply _
  choose I hMeasure hIsFilling using fun j : Fin 2 =>
    actual_reindexed_piece_filling_isometry A hc W₀ Slices D st β W p a (c j) ρ (hID (c j))
      (roots j) (hAt j) (B j) (R j) (C j)
  have hWeight (j : Fin 2) (f : ℝ → ℝ) (T : ℝ) :
      primitiveWeight (Q j).model f T ((I j).primitive (α j)) =
        primitiveWeight (B j) f T (α j) := by
    unfold primitiveWeight
    rw [(I j).length (α j)]
  refine ⟨p,a,rfl,hID,I,hMeasure,hIsFilling,hWeight,?_⟩
  let P := A.model g n p.1
  let hc' := hc g n p.1
  let l := chosenSourceLift P.surface
  let κ := nativeTuple P hc' l p.2.val
  let hi := nativeTuple_injective P hc' l p.2.val
  let hs := nativeTuple_simple P hc' l p.2.val
  let hd := nativeTuple_disjoint P hc' l p.2.val
  let γ (j : Fin 2) := (Q j).primitiveProjection ((I j).primitive (α j))
  have hProjectionWeight (j : Fin 2) (f : ℝ → ℝ) (T : ℝ) :
      primitiveWeight P f T (γ j) = primitiveWeight (B j) f T (α j) := by
    rw [← hWeight j f T]
    unfold primitiveWeight
    rw [show P.curves.length (γ j) = _ from (Q j).length_preserved _]
  refine ⟨hProjectionWeight,?_⟩
  have hDistinct : c 0 ≠ c 1 := fun h => Fin.zero_ne_one (roots.injective (a.vertexEquiv.symm.injective h))
  obtain ⟨hγ₀,hγ₁,hR₀,hR₁,hDisjoint⟩ := actual_regluing_recovers_both_carrier_interiors
    P hc' l (β p.1) κ hi hs hd W₀ (S.regularity g n hg p.1) (c 0) (c 1) hDistinct
    ((I 0).primitive (α 0)) ((I 1).primitive (α 1))
    ((hIsFilling 0 (α 0)).mp (hFill 0)) ((hIsFilling 1 (α 1)).mp (hFill 1))
  have hγ (j : Fin 2) : ¬ SimpleTrace P (γ j) := by
    fin_cases j
    · exact hγ₀
    · exact hγ₁
  refine ⟨hγ,?_,hDisjoint,?_⟩
  · intro j
    fin_cases j
    · exact hR₀
    · exact hR₁
  · obtain ⟨_,_,hUnion⟩ := actual_reglued_carriers_recover_exact_union_cut
      W₀ P hc' (S.regularity g n hg p.1) l (β p.1) κ hi hs hd (c 0) (c 1) hDistinct
      ((I 0).primitive (α 0)) ((I 1).primitive (α 1))
      ((hIsFilling 0 (α 0)).mp (hFill 0)) ((hIsFilling 1 (α 1)).mp (hFill 1))
    apply hUnion.trans
    change (∀ e, ∃ b : Fin 2, (actualDescriptor A hc β D W p).edgeVertex (e,b) = c 0 ∨
      (actualDescriptor A hc β D W p).edgeVertex (e,b) = c 1) ↔ _
    constructor
    · intro h e
      obtain ⟨b,hb⟩ := h e
      refine ⟨if a.flip e then b.rev else b,?_⟩
      rcases hb with hb | hb
      · exact Or.inl ((a.edge_eq e b).symm.trans ((congrArg a.vertexEquiv hb).trans (hAt 0)))
      · exact Or.inr ((a.edge_eq e b).symm.trans ((congrArg a.vertexEquiv hb).trans (hAt 1)))
    · intro h e
      obtain ⟨b,hb⟩ := h e
      refine ⟨if a.symm.flip e then b.rev else b,?_⟩
      rcases hb with hb | hb
      · exact Or.inl ((a.symm.edge_eq e b).symm.trans (congrArg a.vertexEquiv.symm hb))
      · exact Or.inr ((a.symm.edge_eq e b).symm.trans (congrArg a.vertexEquiv.symm hb))

end WP.V5.Stage1.DisjointCarriers
