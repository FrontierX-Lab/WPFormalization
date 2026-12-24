import Papers.WP.Proof.AlgebraicGeometry.ActualClutchFixedTail
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchCartesianJoin

/-! Attach the constant pointed elliptic curve equivariantly on a Cartesian comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable TopologicalSpace SepTree.Cutting
open StableMarkedFamilyOver
local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {g n : ℕ} {S T : Scheme.{0}} {A B : M g (n + 1)}

theorem constant_square {s : S ⟶ pt ℂ} {t : T ⟶ pt ℂ} {f : S ⟶ T} (hf : f ≫ t = s)
    (E : StableMarkedCurveFamily (pt ℂ) 1 1) :
    ∃ v : (cartesianStableFamily E s).prestable.curve ⟶
        (cartesianStableFamily E t).prestable.curve,
      IsPullback v (cartesianStableFamily E s).prestable.projection
        (cartesianStableFamily E t).prestable.projection f ∧
      (cartesianStableFamily E s).prestable.marks 0 ≫ v =
        f ≫ (cartesianStableFamily E t).prestable.marks 0 := by
  let p := E.prestable.projection
  let v := pullback.lift (pullback.fst p s) (pullback.snd p s ≫ f)
    (by rw [Category.assoc,hf,pullback.condition])
  refine ⟨v,?_,?_⟩
  · change IsPullback v (pullback.snd p s) (pullback.snd p t) f
    apply IsPullback.of_right _ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p t)
    rw [pullback.lift_fst,hf]
    exact (IsPullback.of_hasPullback _ _)
  · change cartesianMarks p s E.prestable.marks E.prestable.section_eq 0 ≫ v =
      f ≫ cartesianMarks p t E.prestable.marks E.prestable.section_eq 0
    unfold v
    apply pullback.hom_ext
    · rw [Category.assoc,pullback.lift_fst,cartesianMarks_fst,Category.assoc,cartesianMarks_fst,
        ← Category.assoc,hf]
    rw [Category.assoc,pullback.lift_snd,← Category.assoc,cartesianMarks_snd,
      Category.assoc,cartesianMarks_snd,Category.id_comp,Category.comp_id]

instance Tail.affine (U : Tail A) [IsAffine A.base] : IsAffine U.obj.base := by
  exact inferInstanceAs (IsAffine A.base)

instance Tail.reduced_base (U : Tail A) [IsReduced A.base] : IsReduced U.obj.base := by
  exact inferInstanceAs (IsReduced A.base)

theorem chart_reduced [IsAffine S] [IsReduced S] [IsLocallyNoetherian S]
    (F : StableMarkedCurveFamily S g n) : IsReduced F.prestable.curve := by
  let _ : IsNoetherian S := ⟨⟩
  let _ : Finite (irreducibleComponents S) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  exact reduced F

set_option maxHeartbeats 1200000 in
-- The pushed comparison between total spaces remembers every section other than the attachment.
theorem Tail.lift [IsAffine A.base] [IsReduced A.base] (U : Tail A) (V : Tail B)
    (a : A ⟶ B) :
    ∃ b : U.obj ⟶ V.obj, b.baseMap = a.baseMap ∧ U.i ≫ b.totalMap = a.totalMap ≫ V.i := by
  obtain ⟨v,hv,hb⟩ := constant_square a.ground_eq
    (complexStableOnePointOfCoefficients ⟨(1,0),Or.inl one_ne_zero⟩)
  let _ := chart_reduced U.family
  let _ : IsReduced (pullback V.family.prestable.projection a.baseMap) :=
    chart_reduced (cartesianStableFamily V.family a.baseMap)
  obtain ⟨w,hw,he,_⟩ := extend_cartesian
    (A.family.prestable.section_eq (Fin.last n)) ((fixed A.ground).prestable.section_eq 0)
    U.hi U.hj (B.family.prestable.section_eq (Fin.last n))
    ((fixed B.ground).prestable.section_eq 0) V.hi V.hj (pushout_of_cover U.meet U.cover)
    V.meet V.cover a.square hv (a.marks _) hb
  refine ⟨⟨a.baseMap,w,a.ground_eq,hw,?_⟩,rfl,he⟩
  intro t
  change U.family.prestable.marks t ≫ w = a.baseMap ≫ V.family.prestable.marks t
  rw [U.marks,V.marks,Category.assoc,he,← Category.assoc,a.marks,Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
