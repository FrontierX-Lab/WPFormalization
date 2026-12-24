import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! Isolation of a rational identity under geometric base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K L : Type} [Field K] [Field L] {G : Scheme.{0}}

/-- The geometric identity is the Cartesian pullback of the rational identity. -/
theorem actualStabilizerIdentity_isPullback_fieldExtension
    (q : G ⟶ Spec (CommRingCat.of K)) (e : Spec (CommRingCat.of K) ⟶ G)
    (he : e ≫ q = 𝟙 _) (a : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) :
    IsPullback
      (pullback.lift (a ≫ e) (𝟙 _) (by simp [he])) a (pullback.fst q a) e := by
  let j : Spec (CommRingCat.of L) ⟶ pullback q a :=
    pullback.lift (a ≫ e) (𝟙 _) (by simp [he])
  refine IsPullback.mk' (fst := j) (by simp [j]) ?_ ?_
  · intro T t t' h _
    simpa [j] using congrArg (· ≫ pullback.snd q a) h
  · intro T u v huv
    have h : (u ≫ pullback.snd q a) ≫ a = v := by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, huv]
      simp [he]
    refine ⟨u ≫ pullback.snd q a, ?_, h⟩
    apply pullback.hom_ext
    · rw [Category.assoc, show j ≫ pullback.fst q a = a ≫ e by simp [j],
        ← Category.assoc, h, ← huv]
    · simp [j]

/-- Openness of the singleton of the actual rational identity is equivalent to
openness of the singleton of its geometric identity after extension of fields. -/
theorem actualStabilizerIdentity_isOpen_iff_fieldExtension
    (q : G ⟶ Spec (CommRingCat.of K)) (e : Spec (CommRingCat.of K) ⟶ G)
    (he : e ≫ q = 𝟙 _) (a : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) :
    IsOpen ({e (IsLocalRing.closedPoint K)} : Set G) ↔
      IsOpen ({pullback.lift (f := q) (g := a) (a ≫ e) (𝟙 _) (by simp [he])
        (IsLocalRing.closedPoint L)} : Set ↥(pullback q a)) := by
  let j : Spec (CommRingCat.of L) ⟶ pullback q a :=
    pullback.lift (a ≫ e) (𝟙 _) (by simp [he])
  have hPB : IsPullback j a (pullback.fst q a) e :=
    actualStabilizerIdentity_isPullback_fieldExtension q e he a
  have hSet : (pullback.fst q a) ⁻¹' {e (IsLocalRing.closedPoint K)} =
      {j (IsLocalRing.closedPoint L)} := by
    ext z
    constructor
    · intro hz
      obtain ⟨z', hz', _⟩ := Scheme.exists_preimage_of_isPullback hPB z _ hz
      exact Set.mem_singleton_iff.mpr (hz'.symm.trans (congrArg j (Subsingleton.elim _ _)))
    · intro hz
      have hz' := Set.mem_singleton_iff.mp hz
      subst z
      change (pullback.fst q a) (j (IsLocalRing.closedPoint L)) = e (IsLocalRing.closedPoint K)
      rw [← Scheme.Hom.comp_apply, hPB.w, Scheme.Hom.comp_apply]
      exact congrArg e (Subsingleton.elim _ _)
  have : Surjective a := ⟨fun x ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
  have : Flat a := inferInstance
  have : QuasiCompact a := inferInstance
  change IsOpen ({e (IsLocalRing.closedPoint K)} : Set G) ↔
    IsOpen ({j (IsLocalRing.closedPoint L)} : Set ↥(pullback q a))
  rw [← hSet]
  exact (Flat.isQuotientMap_of_surjective (pullback.fst q a)).isOpen_preimage.symm

/-- The identity section restricted to its actual residue-field fibre. -/
def actualStabilizerResidueIdentity {S : Scheme.{0}} (p : G ⟶ S) (u : S ⟶ G)
    (hu : u ≫ p = 𝟙 _) (s : S) : Spec (S.residueField s) ⟶ p.fiber s :=
  pullback.lift (S.fromSpecResidueField s ≫ u) (𝟙 _) (by simp [hu])

@[reassoc (attr := simp)]
theorem actualStabilizerResidueIdentity_over {S : Scheme.{0}} (p : G ⟶ S) (u : S ⟶ G)
    (hu : u ≫ p = 𝟙 _) (s : S) :
    actualStabilizerResidueIdentity p u hu s ≫ p.fiberToSpecResidueField s = 𝟙 _ := by
  change _ ≫ pullback.snd _ _ = _
  simp [actualStabilizerResidueIdentity]

/-- Isolation of the identity in a true geometric residue fibre is equivalent
to quasi-finiteness of the relative morphism at the corresponding identity. -/
theorem actualStabilizerIdentity_quasiFiniteAt_iff_geometricIdentity_isOpen
    {S : Scheme.{0}} (p : G ⟶ S) [LocallyOfFiniteType p] (u : S ⟶ G)
    (hu : u ≫ p = 𝟙 _) (s : S) (a : Spec (CommRingCat.of L) ⟶ Spec (S.residueField s)) :
    p.QuasiFiniteAt (u s) ↔
      IsOpen ({pullback.lift (f := p.fiberToSpecResidueField s) (g := a)
        (a ≫ actualStabilizerResidueIdentity p u hu s) (𝟙 _) (by simp)
        (IsLocalRing.closedPoint L)} : Set ↥(pullback (p.fiberToSpecResidueField s) a)) := by
  have hOver : p (u s) = s := by
    have hId : (𝟙 S : S ⟶ S) s = s := by
      simp only [Scheme.Hom.id_base, TopCat.coe_id, id_eq]
    exact (Scheme.Hom.comp_apply u p s).symm.trans
      ((congrArg (fun v : S ⟶ S ↦ v s) hu).trans hId)
  have hQF (x : G) (t : S) (h : p x = t) : p.QuasiFiniteAt x ↔
      IsOpen ({(p.fiberHomeo t).symm ⟨x, h⟩} : Set (p.fiber t)) := by
    subst t
    exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber
  have hE : (p.fiberHomeo s).symm ⟨u s, hOver⟩ =
      actualStabilizerResidueIdentity p u hu s (IsLocalRing.closedPoint (S.residueField s)) := by
    have hComp : actualStabilizerResidueIdentity p u hu s ≫ p.fiberι s =
        S.fromSpecResidueField s ≫ u := pullback.lift_fst _ _ _
    apply (p.fiberι s).isEmbedding.injective
    rw [p.fiberι_fiberHomeo_symm, ← Scheme.Hom.comp_apply, hComp, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  rw [hQF (u s) s hOver, hE]
  exact actualStabilizerIdentity_isOpen_iff_fieldExtension (p.fiberToSpecResidueField s)
    (actualStabilizerResidueIdentity p u hu s) (actualStabilizerResidueIdentity_over p u hu s) a

/-- The locus whose geometric residue fibre has an isolated identity is open.
Each residue field may be extended independently, including to its algebraic closure. -/
theorem actualStabilizerGeometricIdentity_openness {S : Scheme.{0}} (p : G ⟶ S)
    [LocallyOfFiniteType p] (u : S ⟶ G) (hu : u ≫ p = 𝟙 _)
    (E : S → Type) [∀ s, Field (E s)]
    (a : ∀ s, Spec (CommRingCat.of (E s)) ⟶ Spec (S.residueField s)) :
    IsOpen {s : S | IsOpen ({pullback.lift (f := p.fiberToSpecResidueField s) (g := a s)
      (a s ≫ actualStabilizerResidueIdentity p u hu s) (𝟙 _) (by simp)
      (IsLocalRing.closedPoint (E s))} :
        Set ↥(pullback (p.fiberToSpecResidueField s) (a s)))} := by
  convert p.isOpen_quasiFiniteAt.preimage u.continuous using 1
  ext s
  exact (actualStabilizerIdentity_quasiFiniteAt_iff_geometricIdentity_isOpen p u hu s (a s)).symm

end WP.AlgebraicGeometry.MarkedCurves
