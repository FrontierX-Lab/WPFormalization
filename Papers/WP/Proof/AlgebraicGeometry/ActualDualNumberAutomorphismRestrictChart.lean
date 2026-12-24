import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Reduction from the genuine dual-number family is surjective on points.
An infinitesimal automorphism therefore preserves every original open chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K : Type) [CommRing K]

private abbrev dualBase := Spec.algebraMap K K[ε]
private abbrev zeroBase := Spec.map (CommRingCat.ofHom (fstHom K K K).toRingHom)

private theorem zeroBase_comp : zeroBase K ≫ dualBase K = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun _ => rfl

private theorem zeroBase_surjective : Surjective (zeroBase K) := by
  constructor
  intro P
  let g := (fstHom K K K).toRingHom
  have hg : Function.Surjective g := fun a => ⟨inl a, rfl⟩
  change P ∈ Set.range (PrimeSpectrum.comap g)
  rw [range_comap_of_surjective K g hg, PrimeSpectrum.mem_zeroLocus]
  intro a ha
  have h₀ : a.fst = 0 := ha
  have hs : a * a = 0 := by
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_mul, h₀, zero_mul, TrivSqZeroExt.fst_zero]
    · simp only [DualNumber.snd_mul, h₀, zero_mul, mul_zero, add_zero, TrivSqZeroExt.snd_zero]
  exact (P.isPrime.mem_or_mem_of_mul_eq_zero hs).elim id id

variable {K} {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

/-- The original curve is included as the actual closed fibre in its
dual-number base change. -/
def actualDualNumberClosedFibre :
    X ⟶ pullback q (dualBase K) :=
  pullback.lift (𝟙 X) (q ≫ zeroBase K) (by
    rw [Category.id_comp, Category.assoc, zeroBase_comp, Category.comp_id])

private theorem actualDualNumberClosedFibre_fst :
    actualDualNumberClosedFibre q ≫ pullback.fst q (dualBase K) = 𝟙 X :=
  pullback.lift_fst _ _ _

private theorem actualDualNumberClosedFibre_snd :
    actualDualNumberClosedFibre q ≫ pullback.snd q (dualBase K) = q ≫ zeroBase K :=
  pullback.lift_snd _ _ _

/-- The original closed fibre and its base map form the actual Cartesian square. -/
theorem actualDualNumberClosedFibre_isPullback :
    IsPullback q (actualDualNumberClosedFibre q) (zeroBase K) (pullback.snd q (dualBase K)) := by
  apply IsPullback.of_isLimit' ⟨(actualDualNumberClosedFibre_snd q).symm⟩
  let v := pullback.fst q (dualBase K)
  let w := pullback.snd q (dualBase K)
  let t (c : PullbackCone (zeroBase K) w) := c.snd ≫ v
  have ht (c : PullbackCone (zeroBase K) w) : t c ≫ q = c.fst := by
    change (c.snd ≫ v) ≫ q = c.fst
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← c.condition,
      Category.assoc, zeroBase_comp, Category.comp_id]
  refine PullbackCone.IsLimit.mk _ t ht ?_ ?_
  · intro c
    apply pullback.hom_ext
    · rw [Category.assoc, actualDualNumberClosedFibre_fst, Category.comp_id]
    · rw [Category.assoc, actualDualNumberClosedFibre_snd, ← Category.assoc, ht, c.condition]
  · intro c u _ hu
    change u = c.snd ≫ v
    rw [← hu, Category.assoc, actualDualNumberClosedFibre_fst, Category.comp_id]

/-- The original closed fibre contains every point of its infinitesimal
base change. -/
theorem actualDualNumberClosedFibre_surjective : Surjective (actualDualNumberClosedFibre q) :=
  MorphismProperty.of_isPullback (P := @Surjective) (actualDualNumberClosedFibre_isPullback q)
    (zeroBase_surjective K)

private theorem fixes_points {Y : Scheme.{0}} (u : Y ⟶ pullback q (dualBase K))
    [Surjective u] (a : pullback q (dualBase K) ≅ pullback q (dualBase K))
    (h : u ≫ a.hom = u) (y : ↥(pullback q (dualBase K))) : a.hom y = y := by
  obtain ⟨z, rfl⟩ := u.surjective y
  exact congrArg (fun f : Y ⟶ pullback q (dualBase K) => f z) h

private theorem range_fixed {U : Scheme.{0}} (i : U ⟶ pullback q (dualBase K))
    (a : pullback q (dualBase K) ≅ pullback q (dualBase K))
    (h : ∀ y, a.hom y = y) : Set.range (i ≫ a.hom) ⊆ Set.range i := by
  rintro _ ⟨x, rfl⟩
  exact ⟨x, (h (i x)).symm⟩

/-- An original infinitesimal automorphism reducing to the identity
restricts to each actual open chart. -/
def actualDualNumberAutomorphismRestrictChart {U : Scheme.{0}}
    (i : U ⟶ pullback q (dualBase K)) [IsOpenImmersion i]
    (a : pullback q (dualBase K) ≅ pullback q (dualBase K))
    (ha : actualDualNumberClosedFibre q ≫ a.hom = actualDualNumberClosedFibre q) : U ≅ U := by
  let : Surjective (actualDualNumberClosedFibre q) := actualDualNumberClosedFibre_surjective q
  have h := fixes_points q (actualDualNumberClosedFibre q) a ha
  have hInv (y : ↥(pullback q (dualBase K))) : a.inv y = y := by
    have h' := h (a.inv y)
    rw [← Scheme.Hom.comp_apply, a.inv_hom_id] at h'
    change y = a.inv y at h'
    exact h'.symm
  let u := IsOpenImmersion.lift i (i ≫ a.hom) (range_fixed q i a h)
  let v := IsOpenImmersion.lift i (i ≫ a.inv) (range_fixed q i a.symm hInv)
  have hu : u ≫ i = i ≫ a.hom := IsOpenImmersion.lift_fac _ _ _
  have hv : v ≫ i = i ≫ a.inv := IsOpenImmersion.lift_fac _ _ _
  exact {
    hom := u
    inv := v
    hom_inv_id := (cancel_mono i).mp (by
      rw [Category.assoc, hv, ← Category.assoc, hu, Category.assoc, a.hom_inv_id,
        Category.comp_id, Category.id_comp])
    inv_hom_id := (cancel_mono i).mp (by
      rw [Category.assoc, hu, ← Category.assoc, hv, Category.assoc, a.inv_hom_id,
        Category.comp_id, Category.id_comp]) }

/-- The restricted arrow is the restriction of the original infinitesimal
automorphism along the same actual chart inclusion. -/
theorem actualDualNumberAutomorphismRestrictChart_over {U : Scheme.{0}}
    (i : U ⟶ pullback q (dualBase K)) [IsOpenImmersion i]
    (a : pullback q (dualBase K) ≅ pullback q (dualBase K))
    (ha : actualDualNumberClosedFibre q ≫ a.hom = actualDualNumberClosedFibre q) :
    (actualDualNumberAutomorphismRestrictChart q i a ha).hom ≫ i = i ≫ a.hom :=
  IsOpenImmersion.lift_fac _ _ _

end WP.AlgebraicGeometry.MarkedCurves
