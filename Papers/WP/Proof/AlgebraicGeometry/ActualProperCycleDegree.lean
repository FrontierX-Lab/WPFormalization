import Papers.WP.Proof.AlgebraicGeometry.ActualFieldPointCycleDegree
import Mathlib.LinearAlgebra.Dimension.Free

/-! Proper pushforward on raw scheme cycles using constant weights. On cycles
supported on closed points, it gives the usual zero-cycle pushforward and degree. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Set
open Function.locallyFinsuppWithin

namespace WP.AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}

/-- The actual residue field extensions of successive scheme maps form a tower. -/
theorem actualResidueDegree_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).residueDegree x = g.residueDegree (f x) * f.residueDegree x := by
  let K := Z.residueField (g (f x))
  let L := Y.residueField (f x)
  let M := X.residueField x
  let : Algebra K L := (g.residueFieldMap (f x)).hom.toAlgebra
  let : Algebra L M := (f.residueFieldMap x).hom.toAlgebra
  let : Algebra K M := ((f ≫ g).residueFieldMap x).hom.toAlgebra
  let : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' (by
    change ((f ≫ g).residueFieldMap x).hom = _
    rw [Scheme.residueFieldMap_comp]
    rfl)
  exact (Module.finrank_mul_finrank K L M).symm

private theorem finite_cycle_support_in_fibre (f : X ⟶ Y) [IsProper f]
    (y : Y) (c : AlgebraicCycle X ℤ) : (f ⁻¹' {y} ∩ Function.support c).Finite := by
  change (f ⁻¹' {y} ∩ Function.support c.toFun).Finite
  exact c.locallyFiniteSupport.finite_inter_support_of_isCompact
    (f.isProperMap.isCompact_preimage isCompact_singleton)

/-- Proper pushforward with constant weights defines an additive map on raw cycles. -/
def actualProperCyclePushforward (f : X ⟶ Y) [IsProper f] :
    AlgebraicCycle X ℤ →+ AlgebraicCycle Y ℤ where
  toFun := AlgebraicCycle.map f (fun _ => ()) (fun _ => ())
  map_zero' := by
    ext y
    rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
    simp
  map_add' c d := by
    ext y
    simp only [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, coe_add, Pi.add_apply,
      add_mul]
    let weight (x : X) : ℤ := AlgebraicCycle.mapCoeff f (fun _ => ()) (fun _ => ()) x
    have finiteWeighted (a : AlgebraicCycle X ℤ) :
        (f ⁻¹' {y} ∩ Function.support (fun x => a x * weight x)).Finite :=
      (finite_cycle_support_in_fibre f y a).subset (fun x hx =>
        ⟨hx.1, fun h => hx.2 (by simp [h])⟩)
    exact finsum_mem_add_distrib' (finiteWeighted c) (finiteWeighted d)

/-- The proper pushforward of a cycle supported on closed points is again supported
on closed points, so the constant-weight map restricts to zero-cycles. -/
theorem actualProperCyclePushforward_closed_support (f : X ⟶ Y) [IsProper f]
    (c : AlgebraicCycle X ℤ) (hc : ∀ x ∈ Function.support c, IsClosed ({x} : Set X)) :
    ∀ y ∈ Function.support (actualProperCyclePushforward f c), IsClosed ({y} : Set Y) := by
  change (AlgebraicCycle.map f (fun _ => ()) (fun _ => ()) c).support ⊆
    {y | IsClosed ({y} : Set Y)}
  unfold AlgebraicCycle.map
  apply Function.locallyFinsupp.support_map_subset_of_forall_mem
    (s := {x | IsClosed ({x} : Set X)})
  · exact hc
  · intro x hx _
    change IsClosed ({f x} : Set Y)
    rw [← Set.image_singleton]
    exact f.isProperMap.isClosedMap {x} hx

private theorem pushforward_apply_congr_of_fibre (f : X ⟶ Y) [IsProper f]
    (y : Y) (c d : AlgebraicCycle X ℤ) (h : ∀ x : X, f x = y → c x = d x) :
    actualProperCyclePushforward f c y = actualProperCyclePushforward f d y := by
  change AlgebraicCycle.map f (fun _ => ()) (fun _ => ()) c y =
    AlgebraicCycle.map f (fun _ => ()) (fun _ => ()) d y
  simp only [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  exact finsum_mem_congr rfl (fun x hx => by rw [h x hx])

@[simp]
theorem actualProperCyclePushforward_single [DecidableEq X] [DecidableEq Y]
    (f : X ⟶ Y) [IsProper f]
    (x : X) (z : ℤ) :
    actualProperCyclePushforward f (single x z) =
      single (f x) (z * (f.residueDegree x : ℤ)) := by
  classical
  ext y
  change (∑ᶠ a ∈ f ⁻¹' {y}, single x z a *
      (AlgebraicCycle.mapCoeff f (fun _ => ()) (fun _ => ()) a : ℤ)) = _
  simp only [AlgebraicCycle.mapCoeff, ite_true]
  rw [finsum_mem_def]
  rw [finsum_eq_sum_of_support_subset _ (s := {x})]
  · by_cases hy : f x = y
    · simp [hy]
    · simp [hy, Ne.symm hy]
  · intro a ha
    by_contra hn
    have hax : a ≠ x := by simpa using hn
    exact ha (by simp [hax])

/-- Proper pushforward with constant weights respects composition, with the residue degrees
multiplying in the tower of actual residue fields. -/
theorem actualProperCyclePushforward_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsProper f] [IsProper g] (c : AlgebraicCycle X ℤ) :
    actualProperCyclePushforward g (actualProperCyclePushforward f c) =
      actualProperCyclePushforward (f ≫ g) c := by
  classical
  ext z
  let t := (finite_cycle_support_in_fibre (f ≫ g) z c).toFinset
  let d : AlgebraicCycle X ℤ := ∑ x ∈ t, single x (c x)
  have hcd (x : X) (hx : (f ≫ g) x = z) : c x = d x := by
    simp only [d, coe_sum, Finset.sum_apply, single_apply, Finset.sum_ite_eq]
    by_cases hc : c x = 0
    · simp [hc]
    · have ht : x ∈ t := by
        change x ∈ (finite_cycle_support_in_fibre (f ≫ g) z c).toFinset
        rw [Set.Finite.mem_toFinset]
        exact ⟨hx, hc⟩
      simp [ht]
  have hout : actualProperCyclePushforward g (actualProperCyclePushforward f c) z =
      actualProperCyclePushforward g (actualProperCyclePushforward f d) z := by
    apply pushforward_apply_congr_of_fibre
    intro y hy
    apply pushforward_apply_congr_of_fibre
    intro x hx
    apply hcd
    exact (congrArg g hx).trans hy
  rw [hout, pushforward_apply_congr_of_fibre (f ≫ g) z c d hcd]
  have hd : actualProperCyclePushforward g (actualProperCyclePushforward f d) =
      actualProperCyclePushforward (f ≫ g) d := by
    simp only [d, map_sum, actualProperCyclePushforward_single, actualResidueDegree_comp,
      Nat.cast_mul]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    ring
  rw [hd]

variable {K : Type u} [Field K]

/-- The additive map yielding zero-cycle degree by proper pushforward to `Spec K`. -/
def actualProperCycleDegree (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] :
    AlgebraicCycle X ℤ →+ ℤ :=
  (actualFieldPointCycleDegree K).toAddMonoidHom.comp (actualProperCyclePushforward p)

/-- An individual point contributes its actual residue degree times its cycle coefficient. -/
@[simp]
theorem actualProperCycleDegree_single [DecidableEq X]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] (x : X) (a : ℤ) :
    actualProperCycleDegree p (single x a) = a * (p.residueDegree x : ℤ) := by
  classical
  change actualFieldPointCycleDegree K (actualProperCyclePushforward p (single x a)) = _
  rw [actualProperCyclePushforward_single]
  change single (p x) (a * (p.residueDegree x : ℤ)) default = _
  have h : (default : Spec (CommRingCat.of K)) = p x := Subsingleton.elim _ _
  rw [h]
  simp

/-- A proper pushforward over the base point preserves the degree of the zero-cycle. -/
theorem actualProperCycleDegree_pushforward (f : X ⟶ Y) (p : Y ⟶ Spec (CommRingCat.of K))
    [IsProper f] [IsProper p]
    (c : AlgebraicCycle X ℤ) :
    actualProperCycleDegree p (actualProperCyclePushforward f c) =
      actualProperCycleDegree (f ≫ p) c := by
  change actualFieldPointCycleDegree K
    (actualProperCyclePushforward p (actualProperCyclePushforward f c)) = _
  rw [actualProperCyclePushforward_comp]
  rfl

end WP.AlgebraicGeometry
