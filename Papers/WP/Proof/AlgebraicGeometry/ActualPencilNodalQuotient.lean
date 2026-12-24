import Papers.WP.Proof.AlgebraicGeometry.ActualPencilRationalFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeNodeChartCover
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageNodalChartCover
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalProjectionEtaleBase
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeChartGeometricFibres

/-! Spread a nodal fibre over a rational base point to an open neighbourhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable
open WP.AlgebraicGeometry.UniversalSmoothing
  WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {K R : Type} [Field K] [CommRing R] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of R))
    {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)}
    (u : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (hb : b ≫ u = 𝟙 _)

include hb in
theorem quotient_base :
    ∃ (m : Ideal R) (hm : m.IsMaximal),
      letI : m.IsMaximal := hm
      letI : Field (R ⧸ m) := Ideal.Quotient.field m
      ∃ e : Spec (CommRingCat.of K) ≅ Spec (CommRingCat.of (R ⧸ m)),
        e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m)) = b := by
  let f := (Spec.preimage b).hom
  have h : Spec.preimage u ≫ Spec.preimage b = 𝟙 _ := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Spec.map_id, hb]
  have hs : Function.Surjective f :=
    fun x => ⟨(Spec.preimage u).hom x, congrArg (fun g => g.hom x) h⟩
  let m := RingHom.ker f
  let hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective f hs
  let e := (RingHom.quotientKerEquivOfSurjective hs).toCommRingCatIso
  refine ⟨m, hm, asIso (Spec.map e.hom), ?_⟩
  change Spec.map e.hom ≫ Spec.map _ = b
  rw [← Spec.map_comp]
  have he : CommRingCat.ofHom (Ideal.Quotient.mk m) ≫ e.hom = Spec.preimage b := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact RingHom.quotientKerEquivOfSurjective_apply_mk hs x
  rw [he, Spec.map_preimage]

include hb in
theorem nodal_quotient (hn : AtWorstNodal (pullback.snd p b)) :
    ∃ (m : Ideal R) (hm : m.IsMaximal),
      letI : m.IsMaximal := hm
      letI : Field (R ⧸ m) := Ideal.Quotient.field m
      let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
      (∃ t : Spec (CommRingCat.of (R ⧸ m)), i t = b (IsLocalRing.closedPoint K)) ∧
        (∃ w : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (R ⧸ m)), i ≫ w = 𝟙 _) ∧
        AtWorstNodal (pullback.fst i p) := by
  obtain ⟨m, hm, e, he⟩ := quotient_base u hb
  let : m.IsMaximal := hm
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
  refine ⟨m, hm, ⟨e.hom (IsLocalRing.closedPoint K),
    congrArg (fun g => g (IsLocalRing.closedPoint K)) he⟩,
    ⟨u ≫ e.hom, ?_⟩, ?_⟩
  · apply (cancel_epi e.hom).mp
    rw [← Category.assoc, he, ← Category.assoc, hb, Category.id_comp, Category.comp_id]
  let h : IsPullback (pullback.fst p b) (pullback.snd p b ≫ e.hom) p i :=
    (IsPullback.of_hasPullback p b).of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      (by simp) (by simp) (by simp) (by simpa only [Iso.refl_hom, Category.comp_id] using he.symm)
  exact atWorstNodal_transport h.flip.isoPullback _ h.flip.isoPullback_hom_fst
    (atWorstNodal_comp_etale_field _ e.hom hn)

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
