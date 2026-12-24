import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechSplitRemainder
import Mathlib.LinearAlgebra.DirectSum.Finite

/-! Bounded support in two Laurent coordinate charts produces finite
projective terms for their original relative section difference. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Finsupp

namespace WP.AlgebraicGeometry

variable {R I : Type} [CommRing R]

private abbrev S (D : Set I) := Finsupp.supported R R D

private theorem supported_projective (D : Set I) : Module.Projective R (S (R := R) D) :=
  Module.Projective.of_equiv (Finsupp.supportedEquivFinsupp D).symm

private theorem supported_finite {D : Set I} (hD : D.Finite) : Module.Finite R (S (R := R) D) := by
  let : Finite ↥D := hD
  let := Fintype.ofFinite ↥D
  exact Module.Finite.equiv (Finsupp.supportedEquivFinsupp D).symm

private def inclusion {D E : Set I} (h : D ⊆ E) : S (R := R) D →ₗ[R] S (R := R) E :=
  Submodule.inclusion (Finsupp.supported_mono h)

private def truncation (D : Set I) : (I →₀ R) →ₗ[R] S (R := R) D := by
  classical
  exact Finsupp.restrictDom R R D

private theorem truncation_apply (D : Set I) (f : I →₀ R) (i : I) :
    ((truncation D f : S (R := R) D) : I →₀ R) i =
      @ite R (i ∈ D) (Classical.propDecidable _) (f i) 0 := rfl

private theorem truncation_fixed (D : Set I) (f : S (R := R) D) :
    truncation D f = f := by
  classical
  exact LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (M := R) (R := R) D) f

private theorem truncation_zeros {D : Set I} {f : I →₀ R}
    (h : ∀ i ∈ D, f i = 0) : truncation D f = 0 := by
  apply Subtype.ext
  ext i
  classical
  rw [truncation_apply]
  by_cases hi : i ∈ D <;> simp [hi, h]

private theorem truncation_mem_diff {D E : Set I} (f : S (R := R) D)
    (h : truncation E (f : I →₀ R) = 0) : (f : I →₀ R) ∈ S (R := R) (D \ E) := by
  rw [Finsupp.mem_supported']
  intro i hi
  classical
  by_cases hd : i ∈ D
  · have he : i ∈ E := by
      by_contra hn
      exact hi ⟨hd, hn⟩
    have hh := congrArg (fun x : S (R := R) E => (x : I →₀ R) i) h
    rwa [truncation_apply, ite_eq_left he] at hh
  · exact (Finsupp.mem_supported' R (f : I →₀ R)).mp f.property i hd

variable (U V L N : Set I) (e : (I →₀ R) ≃ₗ[R] (I →₀ R))

private abbrev Domain := S (R := R) U × S (R := R) V
private abbrev Tail := S (R := R) L × S (R := R) N

/-- The original chart difference in the two given Laurent frames. -/
def actualTwoOpenSupportedDifference : Domain (R := R) U V →ₗ[R] (I →₀ R) :=
  (-((S (R := R) U).subtype)).coprod (e.toLinearMap.comp (S (R := R) V).subtype)

private def sourceInclusion (hl : L ⊆ U) (hn : N ⊆ V) :
    Tail (R := R) L N →ₗ[R] Domain (R := R) U V :=
  (-(inclusion (R := R) hl)).prodMap (inclusion (R := R) hn)

private def sourceProjection : Domain (R := R) U V →ₗ[R] Tail (R := R) L N :=
  (-(truncation L).comp (S (R := R) U).subtype).prodMap
    ((truncation N).comp (S (R := R) V).subtype)

private def targetInclusion : Tail (R := R) L N →ₗ[R] (I →₀ R) :=
  (S (R := R) L).subtype.coprod (e.toLinearMap.comp (S (R := R) N).subtype)

private def targetProjection : (I →₀ R) →ₗ[R] Tail (R := R) L N :=
  let p := truncation (R := R) L
  p.prod ((truncation (R := R) N).comp
    (e.symm.toLinearMap.comp (LinearMap.id - (S (R := R) L).subtype.comp p)))

private theorem sourceSplit (hl : L ⊆ U) (hn : N ⊆ V) :
    Function.LeftInverse (sourceProjection (R := R) U V L N) (sourceInclusion U V L N hl hn) := by
  intro x
  apply Prod.ext
  · change -(truncation L (-(x.1 : I →₀ R))) = x.1
    rw [map_neg, neg_neg, truncation_fixed]
  · exact truncation_fixed N x.2

private theorem targetSplit (hDisjoint : ∀ x : S (R := R) N, ∀ i ∈ L, e x i = 0) :
    Function.LeftInverse (targetProjection L N e) (targetInclusion L N e) := by
  intro x
  have hp : truncation L ((x.1 : I →₀ R) + e x.2) = x.1 := by
    rw [map_add, truncation_fixed, truncation_zeros (hDisjoint x.2), add_zero]
  refine Prod.ext hp ?_
  change truncation N (e.symm ((x.1 : I →₀ R) + e x.2 -
    (truncation L ((x.1 : I →₀ R) + e x.2) : I →₀ R))) = x.2
  rw [hp, show (x.1 : I →₀ R) + e x.2 - x.1 = e x.2 by abel,
    e.symm_apply_apply, truncation_fixed]

private theorem differences_commute (hl : L ⊆ U) (hn : N ⊆ V) :
    (actualTwoOpenSupportedDifference U V e).comp (sourceInclusion U V L N hl hn) =
      targetInclusion L N e := by
  apply LinearMap.ext
  intro x
  change -(-(x.1 : I →₀ R)) + e ↑x.2 = (x.1 : I →₀ R) + e ↑x.2
  rw [neg_neg]

private theorem finiteSourceRemainder (hl : L ⊆ U) (hn : N ⊆ V)
    (hU : (U \ L).Finite) (hV : (V \ N).Finite) :
    Module.Finite R (sourceProjection (R := R) U V L N).ker := by
  let C := S (R := R) (U \ L) × S (R := R) (V \ N)
  let : Module.Finite R (S (R := R) (U \ L)) := supported_finite hU
  let : Module.Finite R (S (R := R) (V \ N)) := supported_finite hV
  let : Module.Finite R C := inferInstance
  let p := sourceProjection (R := R) U V L N
  let j := sourceInclusion (R := R) U V L N hl hn
  let h := sourceSplit (R := R) U V L N hl hn
  let i : C →ₗ[R] Domain (R := R) U V :=
    (inclusion (R := R) (D := U \ L) (E := U) Set.sdiff_subset).prodMap
      (inclusion (R := R) (D := V \ N) (E := V) Set.sdiff_subset)
  apply Module.Finite.of_surjective ((actualSplitTailProjection j p h).comp i)
  intro x
  have hu : truncation L (x.val.1 : I →₀ R) = 0 := by
    have hu' := congrArg (fun w : Tail (R := R) L N => w.1) x.property
    change -(truncation L (x.val.1 : I →₀ R)) = 0 at hu'
    exact neg_eq_zero.mp hu'
  have hv : truncation N (x.val.2 : I →₀ R) = 0 :=
    congrArg (fun w : Tail (R := R) L N => w.2) x.property
  let y : C := (⟨x.val.1, truncation_mem_diff x.val.1 hu⟩,
    ⟨x.val.2, truncation_mem_diff x.val.2 hv⟩)
  have hy : i y = x.val := by
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  refine ⟨y, ?_⟩
  change actualSplitTailProjection j p h (i y) = x
  rw [hy, actualSplitTailProjection_ker]

private theorem finiteTargetRemainder (W : Set I)
    (hDisjoint : ∀ x : S (R := R) N, ∀ i ∈ L, e x i = 0) (hW : W.Finite)
    (hWindow : ∀ i ∉ W, ∃ x : Tail (R := R) L N, Finsupp.single i (1 : R) =
      targetInclusion L N e x) :
    Module.Finite R (targetProjection L N e).ker := by
  let : Module.Finite R (S (R := R) W) := supported_finite hW
  let p := targetProjection L N e
  let j := targetInclusion L N e
  let h := targetSplit L N e hDisjoint
  let q := actualSplitTailProjection j p h
  let s := q.comp (S (R := R) W).subtype
  have hs (i : I) : q (Finsupp.single i (1 : R)) ∈ LinearMap.range s := by
    classical
    by_cases hi : i ∈ W
    · exact ⟨⟨Finsupp.single i 1, Finsupp.single_mem_supported R 1 hi⟩, rfl⟩
    · obtain ⟨x, hx⟩ := hWindow i hi
      rw [hx, actualSplitTailProjection_tail]
      exact Submodule.zero_mem _
  have hq (x : I →₀ R) : q x ∈ LinearMap.range s := by
    have hx : x ∈ Submodule.span R (Set.range fun i : I => Finsupp.single i (1 : R)) := by
      rw [← Set.image_univ, ← Finsupp.supported_eq_span_single, Finsupp.supported_univ]
      exact Submodule.mem_top
    refine Submodule.span_induction (fun z ⟨i, hi⟩ => hi ▸ hs i)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun a b _ hb => by rw [map_smul]; exact Submodule.smul_mem _ a hb) hx
  exact Module.Finite.of_surjective s fun x => by
    have hx := hq (x : I →₀ R)
    rwa [actualSplitTailProjection_ker] at hx

/-- The bounded-support splitting preserves the literal source and overlap tail inclusions. -/
theorem actualTwoOpenSupportedDifference_finiteProjectiveModel_preservesTail
    (hl : L ⊆ U) (hn : N ⊆ V) (W : Set I)
    (hU : (U \ L).Finite) (hV : (V \ N).Finite) (hW : W.Finite)
    (hDisjoint : ∀ x : S (R := R) N, ∀ i ∈ L, e x i = 0)
    (hWindow : ∀ i ∉ W, ∃ x : Tail (R := R) L N, Finsupp.single i (1 : R) =
      (x.1 : I →₀ R) + e x.2) :
    ∃ (A' : Submodule R (Domain (R := R) U V)) (B' : Submodule R (I →₀ R)),
      Module.Finite R A' ∧ Module.Projective R A' ∧ Module.Finite R B' ∧
      Module.Projective R B' ∧
      ∃ (d : A' →ₗ[R] B') (e₀ : Domain (R := R) U V ≃ₗ[R] Tail (R := R) L N × A')
        (e₁ : (I →₀ R) ≃ₗ[R] Tail (R := R) L N × B'),
        (∀ x, e₁ (actualTwoOpenSupportedDifference U V e x) = (LinearMap.id.prodMap d) (e₀ x)) ∧
        (∀ t : Tail (R := R) L N, e₀
          (-(Submodule.inclusion (Finsupp.supported_mono hl) t.1),
            Submodule.inclusion (Finsupp.supported_mono hn) t.2) = (t, 0)) ∧
        (∀ t : Tail (R := R) L N, e₁ ((t.1 : I →₀ R) + e t.2) = (t, 0)) := by
  let d := actualTwoOpenSupportedDifference U V e
  let j₀ := sourceInclusion (R := R) U V L N hl hn
  let r₀ := sourceProjection (R := R) U V L N
  let h₀ := sourceSplit (R := R) U V L N hl hn
  let j₁ := targetInclusion L N e
  let r₁ := targetProjection L N e
  let h₁ := targetSplit L N e hDisjoint
  let : Module.Projective R (S (R := R) U) := supported_projective U
  let : Module.Projective R (S (R := R) V) := supported_projective V
  let : Module.Projective R (Domain (R := R) U V) := inferInstance
  have projectiveSource : Module.Projective R r₀.ker :=
    Module.Projective.of_split r₀.ker.subtype (actualSplitTailProjection j₀ r₀ h₀)
      (LinearMap.ext (actualSplitTailProjection_ker j₀ r₀ h₀))
  have projectiveTarget : Module.Projective R r₁.ker :=
    Module.Projective.of_split r₁.ker.subtype (actualSplitTailProjection j₁ r₁ h₁)
      (LinearMap.ext (actualSplitTailProjection_ker j₁ r₁ h₁))
  obtain ⟨e₀, e₁, h, hA, hB⟩ :=
    actualTwoOpenDifference_splitRemainder_preservesTail d j₀ r₀ h₀ j₁ r₁ h₁
      (differences_commute U V L N e hl hn)
  exact ⟨r₀.ker, r₁.ker, finiteSourceRemainder U V L N hl hn hU hV,
    projectiveSource, finiteTargetRemainder L N e W hDisjoint hW hWindow, projectiveTarget,
    actualTwoOpenSplitRemainder d r₀ j₁ r₁ h₁, e₀, e₁, h, hA, hB⟩

/-- A bounded Laurent cutoff produces finite projective terms for the
original two-open difference over any coefficient ring. The discarded
tail is exactly the identity in matching source and overlap coordinates. -/
theorem actualTwoOpenSupportedDifference_finiteProjectiveModel
    (hl : L ⊆ U) (hn : N ⊆ V) (W : Set I)
    (hU : (U \ L).Finite) (hV : (V \ N).Finite) (hW : W.Finite)
    (hDisjoint : ∀ x : S (R := R) N, ∀ i ∈ L, e x i = 0)
    (hWindow : ∀ i ∉ W, ∃ x : Tail (R := R) L N, Finsupp.single i (1 : R) =
      (x.1 : I →₀ R) + e x.2) :
    ∃ (A' : Submodule R (Domain (R := R) U V)) (B' : Submodule R (I →₀ R)),
      Module.Finite R A' ∧ Module.Projective R A' ∧ Module.Finite R B' ∧
      Module.Projective R B' ∧
      ∃ (d : A' →ₗ[R] B') (e₀ : Domain (R := R) U V ≃ₗ[R] Tail (R := R) L N × A')
        (e₁ : (I →₀ R) ≃ₗ[R] Tail (R := R) L N × B'), ∀ x,
          e₁ (actualTwoOpenSupportedDifference U V e x) = (LinearMap.id.prodMap d) (e₀ x) := by
  obtain ⟨A', B', hA, hpA, hB, hpB, d, e₀, e₁, h, _, _⟩ :=
    actualTwoOpenSupportedDifference_finiteProjectiveModel_preservesTail U V L N e
      hl hn W hU hV hW hDisjoint hWindow
  exact ⟨A', B', hA, hpA, hB, hpB, d, e₀, e₁, h⟩

end WP.AlgebraicGeometry
