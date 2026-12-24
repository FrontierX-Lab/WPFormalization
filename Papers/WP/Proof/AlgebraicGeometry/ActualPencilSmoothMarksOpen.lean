import Papers.WP.Proof.AlgebraicGeometry.ActualPencilRationalFibre

/-! Smoothness and disjointness are detected by the actual ordered fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {S X Y : Scheme.{0}} {p : X ⟶ S} {n : ℕ}

open IsLocalRing WP.Geometry.Prestable
variable {K : Type} [Field K] {q : Y ⟶ Spec (CommRingCat.of K)}
    {b : Spec (CommRingCat.of K) ⟶ S} {v : Y ⟶ X}
    (u : S ⟶ Spec (CommRingCat.of K)) (hb : b ≫ u = 𝟙 _)
    (hv : IsPullback v q p b)

variable [Flat p] [LocallyOfFinitePresentation p]

private theorem smooth_of_residue (s : S) (z : p.fiber s)
    (h : ((p.fiberToSpecResidueField s).stalkMap z).hom.FormallySmooth) :
    p.fiberι s z ∈ p.smoothLocus := by
  suffices ∀ x : X, p.fiberι s z = x → x ∈ p.smoothLocus from this _ rfl
  intro x hx
  have e : p x = s := by
    rw [← hx, ← Scheme.Hom.comp_apply, Scheme.Hom.fiber_fac, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  subst s
  have hz : z = p.asFiber x :=
    (p.fiberι (p x)).isEmbedding.injective (hx.trans (p.fiberι_asFiber x).symm)
  subst z
  exact mem_smoothLocus_of_mem_residue_fibre_smoothLocus p x h

include hb hv in
theorem smooth_mark {t : Spec (CommRingCat.of K) ⟶ Y} (h : SmoothSectionNeighbourhood q t) :
    v (t (closedPoint K)) ∈ p.smoothLocus := by
  obtain ⟨e,a,ha,hq⟩ := rationalFibre u hb hv
  let s := b (closedPoint K)
  let k := p.fiberToSpecResidueField s
  let j := h.j ≫ a.hom
  let _ : IsOpenImmersion h.j := h.open_j
  let _ : Smooth (h.j ≫ q) := h.smooth
  let _ : Smooth (j ≫ k) := by
    change Smooth ((h.j ≫ a.hom) ≫ p.fiberToSpecResidueField _)
    rw [Category.assoc, hq, ← Category.assoc]
    infer_instance
  let _ : LocallyOfFinitePresentation k :=
    MorphismProperty.pullback_snd p (S.fromSpecResidueField s) inferInstance
  rw [← ha, Scheme.Hom.comp_apply]
  apply smooth_of_residue
  change a.hom (t (closedPoint K)) ∈ k.smoothLocus
  rw [← h.factor, Scheme.Hom.comp_apply]
  change h.sectionLift (closedPoint K) ∈ j ⁻¹ᵁ k.smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  trivial

include hb hv in
theorem in_mark_open [IsProper p] (w : Fin n → (S ⟶ X)) (hw : ∀ i, w i ≫ p = 𝟙 _)
    (t : Fin n → (Spec (CommRingCat.of K) ⟶ Y))
    (ht : ∀ i, t i ≫ v = b ≫ w i)
    (hd : Pairwise fun i j => Disjoint (Set.range (t i)) (Set.range (t j)))
    (hs : ∀ i, SmoothSectionNeighbourhood q (t i)) :
    b (closedPoint K) ∈ actualSmoothDisjointMarksOpen p w hw := by
  rw [mem_actualSmoothDisjointMarksOpen]
  have h (i : Fin n) : w i (b (closedPoint K)) = v (t i (closedPoint K)) := by
    rw [← Scheme.Hom.comp_apply, ← ht, Scheme.Hom.comp_apply]
  refine ⟨fun i => (h i).symm ▸ smooth_mark u hb hv (hs i), ?_⟩
  obtain ⟨e,a,ha,_⟩ := rationalFibre u hb hv
  have hi : Function.Injective v := by
    rw [← ha]
    exact (p.fiberι _).isEmbedding.injective.comp a.hom.injective
  intro i j hij he
  rw [h, h] at he
  exact Set.disjoint_left.mp (hd hij) ⟨_, hi he⟩ ⟨_,rfl⟩


end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
