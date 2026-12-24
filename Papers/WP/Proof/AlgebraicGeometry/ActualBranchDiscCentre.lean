import Papers.WP.Proof.AlgebraicGeometry.ActualBranchClosedEvaluation

/-! Specialization of a centred finite affine projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open IsLocalRing


open WP.AlgebraicGeometry.UniversalSmoothing
  WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open TopologicalSpace
local notation:max "pt " R:max => Spec (CommRingCat.of R)

open BranchTrace NodeLaurent Polynomial WP.Geometry.NodeAlgebra
variable {V : Type} [CommRing V] [IsLocalRing V]
local notation "k" => ResidueField V
local notation "ι" => Spec.map (CommRingCat.ofHom (residue V))
variable {n : ℕ} {N : Scheme.{0}} (T : PointedPrestableFamily (pt V) 0 n)
  (j : N ⟶ T.curve)
local notation "q" => j ≫ T.projection
local notation "Y" => pullback (q) ι
local notation "r" => pullback.snd (q) ι
local notation "c" y:max => pullback.fst T.projection ι (induced j T.projection ι y)

variable [IsAlgClosed (ResidueField V)]

theorem disc_centre [LocallyOfFiniteType (q)] [GeometricallyReduced (q)]
    (y : ↥(Y)) (hy : IsClosed ({y} : Set ↥(Y)))
    {P : Type} [CommRing P] [Algebra V P] {F : V[X] →ₐ[V] P}
    (D : Disc T.projection (c y) F)
    {B C : Type} [CommRing B] [CommRing C] [Algebra V B] [Algebra (Localization.Away (F D.s)) B]
    [Algebra (ResidueField V) C] [Algebra B C]
    (w : pt B ⟶ N) [IsOpenImmersion w]
    (hw : IsPullback w (Spec.algebraMap (Localization.Away (F D.s)) B) j D.inc)
    (hb : w ≫ j ≫ T.projection = Spec.algebraMap V B)
    (hC : IsPullback (Spec.algebraMap B C) (Spec.algebraMap (ResidueField V) C)
      (Spec.algebraMap V B) ι)
    (z : C)
    (hz : algebraMap B C (algebraMap (Localization.Away (F D.s)) B
      (algebraMap P (Localization.Away (F D.s)) (F X))) = z) :
    _root_.IsReduced C ∧
    ∃ (a : pt C ⟶ (Y)) (v : C →ₐ[k] (k)), IsOpenImmersion a ∧ v z = 0 ∧
      (∀ u : C →ₐ[k] (k), u z = 0 →
        ∃ t : pt (Localization.Away (F D.s)), D.inc t = c (a (evaluationPoint u)) ∧
          algebraMap P (Localization.Away (F D.s)) (F X) ∈ t.asIdeal) ∧
      (Good (Spec.algebraMap (k) C) (rational v) → Good (r) y) := by
  let H := Localization.Away (F D.s)
  let b := Spec.algebraMap H B
  let e := Spec.algebraMap B C
  let f := pullback.fst (q) ι
  have hj (x : ↥(Y)) : j (f x) = c x :=
    congrArg (fun m => m x) (induced_pullback j T.projection ι).w
  obtain ⟨t,ht,ht'⟩ := Scheme.exists_preimage_of_isPullback hw (f y) D.point
    ((hj y).trans D.atPoint.symm)
  rw [← hb] at hC
  obtain ⟨h,a,v,ho,ha,_,hv,hg⟩ := source_fibre (q) ι w e hC y hy t ht
  refine ⟨h,a,v,ho,?_,?_,hg⟩
  · have he : b (e (evaluationPoint v)) = D.point := by
      rw [evaluation_rational,hv]
      exact ht'
    have hm := D.origin
    rw [← he] at hm
    rw [← hz]
    exact hm
  intro u hu
  refine ⟨b (e (evaluationPoint u)),?_,?_⟩
  · have h : e ≫ b ≫ D.inc = a ≫ f ≫ j := by
      rw [← Category.assoc a,show a ≫ f = e ≫ w from ha,Category.assoc,
        show b ≫ D.inc = w ≫ j from hw.w.symm]
    exact (congrArg (fun m => m (evaluationPoint u)) h).trans (hj _)
  change u (algebraMap B C (algebraMap H B _)) = 0
  rw [hz,hu]
end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
