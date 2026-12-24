import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreTraitExtend
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreUnique

/-! Comparison of any generic isomorphism contraction over a reduced valuation base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Trait

variable {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]

local notation "S" => Spec (CommRingCat.of R)
local notation "η" => Spec.algebraMap R K

theorem retained {T : Scheme.{0}} {A : StableMarkedCurveFamily T g (n + 1)}
    {E : StableMarkedCurveFamily T g n}
    (r : A.prestable.curve ⟶ E.prestable.curve)
    (h : r ≫ E.prestable.projection = A.prestable.projection)
    (hm : ∀ t : Fin n, A.prestable.marks t.succ ≫ r = E.prestable.marks t)
    {L : Type} [Field L] [IsAlgClosed L] (y : Spec (CommRingCat.of L) ⟶ T)
    (_he : IsIso (fibreMap y r h)) : Retained y A.prestable := by
  let q := pullback.snd A.prestable.projection y
  let p := pullback.snd E.prestable.projection y
  let s := fun t : Fin n => fibreMarks A.prestable y t.succ
  let u := fibreMarks E.prestable y
  let e : MarkedFamilyIso q p s u :=
    ⟨asIso (fibreMap y r h),fibreMap_snd y r h,fun t =>
      (fibre_mark (F := A) (G := E) h (hm t).symm y).symm⟩
  let _ : Finite (MarkedFamilyIso p p u u) := E.stable L y
  exact Finite.of_injective e.automorphismEquiv e.automorphismEquiv.injective

theorem identify {A : StableMarkedCurveFamily (S) g (n + 1)}
    (D : Drop A) {E : StableMarkedCurveFamily (S) g n}
    (r : A.prestable.curve ⟶ E.prestable.curve)
    (h : r ≫ E.prestable.projection = A.prestable.projection)
    (hm : ∀ t : Fin n, A.prestable.marks t.succ ≫ r = E.prestable.marks t)
    (hr : 2 < 2 * g + n) (q : (S) ⟶ k) [IsLocallyNoetherian (S)]
    (_hi : IsIso (fibreMap (η) D.c D.over_base)) (_hj : IsIso (fibreMap (η) r h)) :
    ∃ b : D.old ⟶ E, D.c ≫ b.iso.hom = r := by
  let f := fibreMap (η) D.c D.over_base
  let w := fibreMap (η) r h
  let P := D.old.prestable.projection
  let Q := E.prestable.projection
  let a : cartesianStableFamily D.old (η) ⟶ cartesianStableFamily E (η) := {
    iso := (asIso f).symm ≪≫ asIso w
    hom_over := by
      change (inv f ≫ w) ≫ pullback.snd Q (η) = pullback.snd P (η)
      rw [Category.assoc,show w ≫ _ = _ from fibreMap_snd (η) r h,
        ← fibreMap_snd (η) D.c D.over_base, IsIso.inv_hom_id_assoc]
    marks := by
      intro t
      have hm₁ := fibre_mark (F := A) (G := D.old) D.over_base (D.marks t).symm (η)
      have hm₂ := fibre_mark (F := A) (G := E) h (hm t).symm (η)
      change _ ≫ inv f ≫ w = _
      rw [hm₁,hm₂,Category.assoc,IsIso.hom_inv_id_assoc] }
  obtain ⟨b,hb⟩ := extend hr q a
  let _ := E.prestable.proper
  let _ := A.prestable.flat
  let _ := A.prestable.lfp
  let _ := chart_reduced A
  let _ : IsDominant (pullback.fst A.prestable.projection (η)) := by
    constructor
    rw [DenseRange, Scheme.Pullback.range_fst]
    exact (dominant_fractionSpec R K).denseRange.preimage A.prestable.projection.isOpenMap
  refine ⟨b,ext_of_isDominant_of_isSeparated Q ?_ (pullback.fst A.prestable.projection (η)) ?_⟩
  · rw [Category.assoc,b.hom_over,D.over_base,h]
  rw [← Category.assoc,← fibreMap_fst (η) D.c D.over_base,Category.assoc,hb,
    ← fibreMap_fst (η) r h]
  change f ≫ (inv f ≫ w) ≫ _ = w ≫ _
  rw [Category.assoc,IsIso.hom_inv_id_assoc]


end Trait

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
