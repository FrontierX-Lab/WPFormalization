import Papers.WP.Proof.AlgebraicGeometry.ActualPencilNodalQuotient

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

variable [Flat p] [LocallyOfFinitePresentation p]

private theorem mem_smooth_of_residue (s : Spec (CommRingCat.of R)) (z : p.fiber s)
    (h : ((p.fiberToSpecResidueField s).stalkMap z).hom.FormallySmooth) :
    p.fiberι s z ∈ p.smoothLocus := by
  generalize hx : p.fiberι s z = x
  have hs : p x = s := by
    rw [← hx, ← Scheme.Hom.comp_apply, Scheme.Hom.fiber_fac, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  subst s
  have hz : z = p.asFiber x :=
    (p.fiberι (p x)).isEmbedding.injective (hx.trans (p.fiberι_asFiber x).symm)
  subst z
  exact mem_smoothLocus_of_mem_residue_fibre_smoothLocus p x h

include hb in
theorem smooth_at_rational_fibre (z : ↥(pullback b p))
    (h : SmoothAt (pullback.fst b p) z) : pullback.snd b p z ∈ p.smoothLocus := by
  obtain ⟨e, a, ha, hq⟩ := rationalFibre u hb (IsPullback.of_hasPullback b p).flip
  obtain ⟨V, j, hj, t, ht, hd⟩ := h
  let s := b (IsLocalRing.closedPoint K)
  let k := p.fiberToSpecResidueField s
  let : LocallyOfFinitePresentation k :=
    MorphismProperty.pullback_snd p ((Spec (CommRingCat.of R)).fromSpecResidueField s) inferInstance
  let : Smooth (j ≫ pullback.fst b p) := SmoothOfRelativeDimension.smooth 1 _
  let : Smooth ((j ≫ a.hom) ≫ k) := by
    change Smooth ((j ≫ a.hom) ≫ p.fiberToSpecResidueField _)
    rw [Category.assoc, hq, ← Category.assoc]
    infer_instance
  rw [← ha, Scheme.Hom.comp_apply]
  apply mem_smooth_of_residue
  change a.hom z ∈ k.smoothLocus
  rw [← ht, ← Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage,
    Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  trivial

include hb in
theorem nodal_chart_at_rational_fibre (hn : AtWorstNodal (pullback.snd p b))
    (x : X) (hx : p x = b (IsLocalRing.closedPoint K)) :
    ∃ (Z : Scheme.{0}) (j : Z ⟶ X) (t : Z), j t = x ∧ Etale j ∧
      HasActualNodalFieldFibres (j ≫ p) := by
  obtain ⟨m, hm, ⟨t, ht⟩, ⟨w, hw⟩, h⟩ := nodal_quotient p u hb hn
  let : m.IsMaximal := hm
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
  obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := p) t x
    (ht.trans hx.symm)
  rcases h z with hs | hn'
  · have hs' := smooth_at_rational_fibre p w hw z hs
    rw [hz] at hs'
    obtain ⟨A, j, v, hv, hj, hd⟩ :=
      actualSmoothRelativeDimensionOne_neighbourhood_of_fibre p i x z hz hs' hs
    refine ⟨_, j, v, hv, inferInstance, ?_⟩
    intro L _ r
    let : SmoothOfRelativeDimension 1 (pullback.snd (j ≫ p) r) :=
      MorphismProperty.pullback_snd (j ≫ p) r hd
    exact atWorstNodal_of_smooth _
  obtain ⟨B, _, _, a, Z, v, j, n, hB, hj, he, hv, hp⟩ :=
    relativeNodeOriginalEtaleChart_of_schemeClosedFibre_arbitraryBase p m z (Classical.choice hn')
  refine ⟨Z, j, v, hv.trans hz, hj, ?_⟩
  rw [hp, ← Category.assoc]
  intro L _ r
  apply actualNodalProjection_compEtaleBase _ _ _ r
  intro M _ d
  apply actualNodalFieldFibres_precompEtale _ n _ d
  intro N _ y
  rw [← Spec.map_preimage y]
  exact NodeTensor.chartGround_fieldFibre_atWorstNodal a (Spec.preimage y).hom

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
