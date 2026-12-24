import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The two actual closed ideals of a reduced union have zero intersection.
On affines, two compatible quotient sections lift uniquely across this union. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A reduced scheme which is set-theoretically covered by two closed
immersions is covered schematically by their actual closed ideals. -/
theorem closedUnion_ker_inf_eq_bot {X Y Z : Scheme.{0}} [IsReduced X]
    (i : Y ⟶ X) (j : Z ⟶ X) [IsClosedImmersion i] [IsClosedImmersion j]
    (h : Set.range i ∪ Set.range j = Set.univ) : i.ker ⊓ j.ker = ⊥ := by
  have hSupp : i.ker.support ⊔ j.ker.support = ⊤ := by
    apply SetLike.coe_injective
    rw [TopologicalSpace.Closeds.coe_sup, Scheme.Hom.support_ker, Scheme.Hom.support_ker]
    rw [i.isClosedEmbedding.isClosed_range.closure_eq,
      j.isClosedEmbedding.isClosed_range.closure_eq]
    exact h
  have hRad := congrArg Scheme.IdealSheafData.vanishingIdeal hSupp
  rw [Scheme.IdealSheafData.vanishingIdeal_sup, Scheme.IdealSheafData.vanishingIdeal_support,
    Scheme.IdealSheafData.vanishingIdeal_support, Scheme.IdealSheafData.vanishingIdeal_top,
    Scheme.nilradical_eq_bot] at hRad
  apply le_antisymm _ bot_le
  calc
    i.ker ⊓ j.ker ≤ i.ker.radical ⊓ j.ker.radical :=
      inf_le_inf (Scheme.IdealSheafData.le_radical i.ker)
        (Scheme.IdealSheafData.le_radical j.ker)
    _ = ⊥ := hRad

section Affine

variable {R : Type} [CommRing R] (I J : Ideal R)

private theorem quotientPair_unique (hIJ : I ⊓ J = ⊥) {a b : R}
    (hI : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b)
    (hJ : Ideal.Quotient.mk J a = Ideal.Quotient.mk J b) : a = b := by
  have h : a - b ∈ I ⊓ J := ⟨Ideal.Quotient.eq.mp hI, Ideal.Quotient.eq.mp hJ⟩
  rw [hIJ, Ideal.mem_bot] at h
  exact sub_eq_zero.mp h

private theorem quotientPair_exists (x : R ⧸ I) (y : R ⧸ J)
    (hxy : Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ J) x =
      Ideal.Quotient.factor (le_sup_right : J ≤ I ⊔ J) y) :
    ∃ z : R, Ideal.Quotient.mk I z = x ∧ Ideal.Quotient.mk J z = y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hmem : a - b ∈ I ⊔ J := Ideal.Quotient.eq.mp hxy
  obtain ⟨v, hv, w, hw, heq⟩ := Submodule.mem_sup.mp hmem
  refine ⟨a - v, Ideal.Quotient.eq.mpr ?_, Ideal.Quotient.eq.mpr ?_⟩
  · rw [sub_right_comm, sub_self, zero_sub]
    exact I.neg_mem hv
  · rw [sub_right_comm, ← heq, add_sub_cancel_left]
    exact hw

private abbrev qI := CommRingCat.ofHom (Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ J))
private abbrev qJ := CommRingCat.ofHom (Ideal.Quotient.factor (le_sup_right : J ≤ I ⊔ J))

private def quotientPair_lift (c : PullbackCone (qI I J) (qJ I J)) (a : c.pt) : R :=
  (quotientPair_exists I J (c.fst.hom a) (c.snd.hom a) (by
    exact congrArg (fun f : c.pt ⟶ CommRingCat.of (R ⧸ I ⊔ J) => f.hom a) c.condition)).choose

private theorem quotientPair_lift_spec (c : PullbackCone (qI I J) (qJ I J)) (a : c.pt) :
    Ideal.Quotient.mk I (quotientPair_lift I J c a) = c.fst.hom a ∧
      Ideal.Quotient.mk J (quotientPair_lift I J c a) = c.snd.hom a :=
  (quotientPair_exists I J (c.fst.hom a) (c.snd.hom a) (by
    exact congrArg (fun f : c.pt ⟶ CommRingCat.of (R ⧸ I ⊔ J) => f.hom a) c.condition)).choose_spec

/-- The affine closed-union diagram is the actual pullback of coordinate
rings through the quotient by the sum of the two closed ideals. -/
theorem reducedClosedUnion_quotient_isPullback (hIJ : I ⊓ J = ⊥) :
    IsPullback (CommRingCat.ofHom (Ideal.Quotient.mk I))
      (CommRingCat.ofHom (Ideal.Quotient.mk J)) (qI I J) (qJ I J) := by
  refine IsPullback.of_isLimit' ⟨rfl⟩ (PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_)
  · intro c
    let hz := quotientPair_lift_spec I J c
    exact CommRingCat.ofHom {
      toFun := quotientPair_lift I J c
      map_zero' := quotientPair_unique I J hIJ (by rw [(hz 0).1, map_zero, map_zero])
        (by rw [(hz 0).2, map_zero, map_zero])
      map_one' := quotientPair_unique I J hIJ (by rw [(hz 1).1, map_one, map_one])
        (by rw [(hz 1).2, map_one, map_one])
      map_add' a b := quotientPair_unique I J hIJ
        (by rw [(hz (a + b)).1, map_add, map_add, (hz a).1, (hz b).1])
        (by rw [(hz (a + b)).2, map_add, map_add, (hz a).2, (hz b).2])
      map_mul' a b := quotientPair_unique I J hIJ
        (by rw [(hz (a * b)).1, map_mul, map_mul, (hz a).1, (hz b).1])
        (by rw [(hz (a * b)).2, map_mul, map_mul, (hz a).2, (hz b).2]) }
  · intro c
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (quotientPair_lift_spec I J c a).1
  · intro c
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (quotientPair_lift_spec I J c a).2
  · intro c m hI hJ
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    apply quotientPair_unique I J hIJ
    · rw [show Ideal.Quotient.mk I (m.hom a) = c.fst.hom a from congrArg
          (fun f : c.pt ⟶ CommRingCat.of (R ⧸ I) => f.hom a) hI]
      exact (quotientPair_lift_spec I J c a).1.symm
    · rw [show Ideal.Quotient.mk J (m.hom a) = c.snd.hom a from congrArg
          (fun f : c.pt ⟶ CommRingCat.of (R ⧸ J) => f.hom a) hJ]
      exact (quotientPair_lift_spec I J c a).2.symm

end Affine

end WP.AlgebraicGeometry.MarkedCurves
