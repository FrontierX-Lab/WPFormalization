import Papers.WP.Proof.AlgebraicGeometry.ActualStableSingleCoverOverlapIso
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePseudofunctorCechCocycle

/-! Recover the complete descent datum from the marked Čech arrow on the literal pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T U : Scheme.{0}} {g n : ℕ} (u : T ⟶ S)

private abbrev M (g n : ℕ) := stableMarkedFamilyPseudofunctor g n

private def comparison (H : StableMarkedCurveFamily S g n)
    (i : U ⟶ T) (q : U ⟶ S) (h : i ≫ u = q) :
    cartesianStableFamily H q ≅ cartesianStableFamily (cartesianStableFamily H u) i :=
  (Cat.Hom.toNatIso ((M g n).mapComp' u.op.toLoc i.op.toLoc q.op.toLoc
    (by subst q; rfl))).app H

private theorem comparison_eq (H : StableMarkedCurveFamily S g n)
    (i : U ⟶ T) (q : U ⟶ S) (h : i ≫ u = q) :
    comparison u H i q h =
      eqToIso (congrArg (cartesianStableFamily H) h.symm) ≪≫
        ((cartesianStableFamilyComposition u i).app H).symm := by
  subst q
  rw [eqToIso_refl, Iso.refl_trans]
  let E := M g n
  let t : E.obj (.mk (op S)) := H
  have hc : E.mapComp' u.op.toLoc i.op.toLoc (u.op.toLoc ≫ i.op.toLoc) rfl =
      E.mapComp u.op.toLoc i.op.toLoc := E.mapComp'_eq_mapComp _ _
  exact congrArg (fun c => (Cat.Hom.toNatIso c).app t) hc

private theorem canonicalHom (H : StableMarkedCurveFamily S g n)
    (q : U ⟶ S) (i j : U ⟶ T) (hi : i ≫ u = q) (hj : j ≫ u = q) :
    (((M g n).toDescentData (fun _ : Unit => u)).obj H).hom q (i₁ := ()) (i₂ := ()) i j hi hj =
      (comparison u H i q hi).inv ≫ (comparison u H j q hj).hom := by
  rfl

local notation "l" => pullback.fst u u
local notation "r" => pullback.snd u u

private theorem canonicalFactor (H : StableMarkedCurveFamily S g n) :
    (comparison u H l (l ≫ u) rfl).symm ≪≫
        (comparison u H r (l ≫ u) pullback.condition.symm) =
      stableMarkedCartesianCechTransition u H := by
  rw [comparison_eq, comparison_eq, eqToIso_refl, Iso.refl_trans]
  rfl

variable (D : ActualStableSingleCoverData u g n)
private abbrev datumFamily : StableMarkedCurveFamily T g n := D.obj ()

private theorem conjugation {C : Type*} [Category C] {A B A' B' : C}
    (x : A ≅ A') (y : B ≅ B') (d : A ≅ B) (c : A' ≅ B')
    (h : x ≪≫ c = d ≪≫ y) :
    x.inv ≫ d.hom ≫ y.hom = c.hom := by
  have hh := congrArg Iso.hom h
  rw [Iso.trans_hom, Iso.trans_hom] at hh
  rw [← hh, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 1150000 in
-- Compare the actual pseudofunctor descent maps before taking the isomorphism on all tests.
/-- The comparison of the marked arrow with the canonical transition identifies
the original datum on all tests with the one induced by the recovered family. -/
def actualStableCartesianDescentRecovery
    (H : StableMarkedCurveFamily S g n) (b : datumFamily u D ≅ cartesianStableFamily H u)
    (hb : (cartesianStableFamilyFunctor l).mapIso b ≪≫ stableMarkedCartesianCechTransition u H =
      actualStablePseudofunctorCechArrow u D ≪≫ (cartesianStableFamilyFunctor r).mapIso b) :
    ((M g n).toDescentData (fun _ : Unit => u)).obj H ≅ D := by
  let E := ((M g n).toDescentData (fun _ : Unit => u)).obj H
  refine (actualStableSingleCoverIsoOfOverlap u D E b l r (l ≫ u) rfl
    pullback.condition.symm (IsPullback.of_hasPullback u u) ?_).symm
  have h := conjugation ((cartesianStableFamilyFunctor l).mapIso b)
    ((cartesianStableFamilyFunctor r).mapIso b) (actualStablePseudofunctorCechArrow u D)
    (stableMarkedCartesianCechTransition u H) hb
  unfold E
  rw [canonicalHom]
  have hh := congrArg Iso.hom (canonicalFactor u H)
  change (comparison u H l (l ≫ u) rfl).inv ≫
    (comparison u H r (l ≫ u) pullback.condition.symm).hom = _ at hh
  rw [hh]
  change (cartesianStableFamilyFunctor l).map b.inv ≫
      (actualStablePseudofunctorCechArrow u D).hom ≫
        (cartesianStableFamilyFunctor r).map b.hom =
    (stableMarkedCartesianCechTransition u H).hom
  exact h

end WP.AlgebraicGeometry.MarkedCurves
