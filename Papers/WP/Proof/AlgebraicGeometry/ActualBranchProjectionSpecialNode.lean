import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionDisc

/-! Identification of the closed point of the actual relative node with the split origin. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial IsLocalRing
open SepTree SepTree.AxisChart
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

variable {R K : Type} [CommRing R] [Field K]

theorem split_change (d : R) (ρ : R →+* K) (hd : ρ d = 0) :
    ∃ u : NodeModel K ⟶ Spec (CommRingCat.of (NodeRing R d)),
      IsPullback u (nodeGround K) (Spec.algebraMap R (NodeRing R d))
        (Spec.map (CommRingCat.ofHom ρ)) ∧
      nodeX d ∈ (u (nodeOrigin K)).asIdeal ∧ nodeY d ∈ (u (nodeOrigin K)).asIdeal := by
  have hi : NodeTensor.equationIdeal K 0 = nodeIdeal K := by
    simp [NodeTensor.equationIdeal, NodeTensor.equation, nodeIdeal]
  let e : NodeRing K 0 ≃ₐ[K] CoordinateRing K := Ideal.quotientEquivAlgOfEq K hi
  let a := Spec.map e.toRingEquiv.toCommRingCatIso.hom
  have : IsIso a := inferInstanceAs (IsIso (Spec.map e.toRingEquiv.toCommRingCatIso.hom))
  let v := Spec.map (CommRingCat.ofHom (NodeTensor.coefficientChangeAt ρ d 0 hd))
  let u := a ≫ v
  have h : a ≫ Spec.algebraMap K (NodeRing K 0) = nodeGround K := by
    unfold a Spec.algebraMap nodeGround
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.commutes))
  refine ⟨u, ?_, ?_, ?_⟩
  · have H : IsPullback v (Spec.algebraMap K (NodeRing K 0))
        (Spec.algebraMap R (NodeRing R d)) (Spec.map (CommRingCat.ofHom ρ)) :=
      NodeTensor.coefficientChangeAt_isPullback ρ d 0 hd
    exact H.of_iso' (asIso a) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [u]) (by simpa using h) (by simp) (by simp)
  · change nodeResidue K (e (NodeTensor.coefficientChangeAt ρ d 0 hd (nodeX d))) = 0
    rw [show NodeTensor.coefficientChangeAt ρ d 0 hd (nodeX d) = nodeX (0 : K) from
      NodeTensor.coefficientChangeAt_x _ _ _ _]
    exact nodeResidue_xClass K
  · change nodeResidue K (e (NodeTensor.coefficientChangeAt ρ d 0 hd (nodeY d))) = 0
    rw [show NodeTensor.coefficientChangeAt ρ d 0 hd (nodeY d) = nodeY (0 : K) from
      NodeTensor.coefficientChangeAt_y _ _ _ _]
    exact nodeResidue_yClass K

variable [IsLocalRing R]

theorem origin_change (d : R) (P : Spec (CommRingCat.of (NodeRing R d)))
    (hb : Spec.algebraMap R (NodeRing R d) P = closedPoint R)
    (hx : nodeX d ∈ P.asIdeal) (hy : nodeY d ∈ P.asIdeal) :
    ∃ u : NodeModel (ResidueField R) ⟶ Spec (CommRingCat.of (NodeRing R d)),
      IsPullback u (nodeGround _) (Spec.algebraMap R (NodeRing R d))
        (Spec.map (CommRingCat.ofHom (residue R))) ∧ u (nodeOrigin _) = P := by
  let k := ResidueField R
  let o := nodeOrigin k
  have hd : residue R d = 0 := by
    rw [residue_eq_zero_iff]
    change d ∈ (closedPoint R).asIdeal
    rw [← hb]
    change algebraMap R (NodeRing R d) d ∈ P.asIdeal
    rw [← node_product]
    exact P.asIdeal.mul_mem_right _ hx
  obtain ⟨u, hu, ht, hs⟩ := split_change d (residue R) hd
  refine ⟨u, hu, ?_⟩
  let Q := u o
  have he : Spec.algebraMap R (NodeRing R d) Q = closedPoint R := by
    change (u ≫ Spec.algebraMap R _) o = _
    rw [hu.w, Scheme.Hom.comp_apply, Subsingleton.elim (nodeGround k o) (closedPoint k)]
    exact comap_closedPoint (residue R)
  have hc (r : R) : algebraMap R _ r ∈ Q.asIdeal ↔ algebraMap R _ r ∈ P.asIdeal :=
    SetLike.ext_iff.mp (congrArg PrimeSpectrum.asIdeal (he.trans hb.symm)) r
  apply PrimeSpectrum.ext
  ext z
  obtain ⟨a, h⟩ := constant_at_origin d (Q.asIdeal ⊓ P.asIdeal) ⟨ht, hx⟩ ⟨hs, hy⟩ z
  constructor
  · intro hz
    exact (P.asIdeal.sub_mem_iff_left
      ((hc a).mp ((Q.asIdeal.sub_mem_iff_right hz).mp h.1))).mp h.2
  · intro hz
    exact (Q.asIdeal.sub_mem_iff_left
      ((hc a).mpr ((P.asIdeal.sub_mem_iff_right hz).mp h.2))).mp h.1

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
