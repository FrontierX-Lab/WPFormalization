import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetArcLine

/-! Resolve a collision along any prescribed formal arc of the underlying marked curve. -/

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

namespace Arc

open PencilSlice

open SepTree

theorem moving (E : StableMarkedCurveFamily A g n) (t : Fin n) :
    ∃ a : A ⟶ E.prestable.curve, a ≫ E.prestable.projection = 𝟙 _ ∧
      a ≠ E.prestable.marks t ∧ o ≫ a = o ≫ E.prestable.marks t := by
  obtain ⟨C⟩ := EtaleAxis.marked E t
  have h : o ≫ value (PowerSeries.X : R) = o ≫ C.lift ≫ C.coord := by
    rw [C.zero]
    apply Vertical.axis_value_zero
    have hh := (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom aug)) (PowerSeries.X : R)).symm
    exact hh.trans ((congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
      (PowerSeries.constantCoeff_X (R := ℂ))).trans (map_zero _))
  obtain ⟨u,hu,hv⟩ := lift C.coord (value PowerSeries.X) (o ≫ C.lift)
    (h.trans (Category.assoc _ _ _).symm)
  refine ⟨u ≫ C.inc,?_,?_,?_⟩
  · rw [Category.assoc,← C.base,← Category.assoc,hv,value_base]
  · intro he
    have hh : u = C.lift := (cancel_mono C.inc).mp (he.trans C.fac.symm)
    rw [hh,C.zero] at hv
    have hz := DFunLike.congr_fun (sp_inj hv) Polynomial.X
    change Polynomial.eval 0 Polynomial.X = Polynomial.eval (PowerSeries.X : R) Polynomial.X at hz
    rw [Polynomial.eval_X,Polynomial.eval_X] at hz
    exact PowerSeries.X_ne_zero hz.symm
  rw [← Category.assoc,hu,Category.assoc,C.fac]

theorem insert (hr : 2 < 2 * g + n) {B : Scheme.{0}}
    (F : StableMarkedCurveFamily B g n) (t : Fin n)
    (z : k ⟶ B) (p : A ⟶ B) (hp : o ≫ p = z) :
    ∃ G : Family g (n + 1), IsAffine G.base ∧ IsReduced G.base ∧
      ∃ (v : A ⟶ G.base) (U : Lift hr (cartesianStableFamily F z)),
        U.point = (cartesianStableFamily F z).prestable.marks t ∧
        v ≫ G.ground = pi ∧ Nonempty (U.source ⟶ cartesianStableFamily G.family (o ≫ v)) ∧
        ∀ [IsAffine G.base] [IsReduced G.base],
          Nonempty (cartesianStableFamily (drop hr G).old v ⟶ cartesianStableFamily F p) := by
  let E := cartesianStableFamily F p
  obtain ⟨a,ha,hne,he⟩ := moving E t
  have hx : a (IsLocalRing.closedPoint R) = E.prestable.marks t (IsLocalRing.closedPoint R) := by
    rw [← closed,← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,he]
  have := E.prestable.proper
  obtain ⟨L⟩ := Collision.make (R := R) E t a ha hne hx
  let M := Trait.modified L hx
  let G : Family g (n + 1) := ⟨A,inferInstance,pi,M⟩
  let _ : IsAffine G.base := inferInstanceAs (IsAffine A)
  let _ : IsReduced G.base := inferInstanceAs (IsReduced A)
  let H := drop hr G
  obtain ⟨b,hb⟩ := Trait.comparison L hx hr pi H
  let f := (cartesianStableFamilyFunctor o).map b ≫ (stage F p o z hp).hom
  let U : Lift hr (cartesianStableFamily F z) := ⟨G,inferInstance,inferInstance,o,opi,f⟩
  refine ⟨G,inferInstance,inferInstance,𝟙 _,U,(U.point_eq_iff t).mpr ?_,Category.id_comp _,
    ?_,⟨(cartesianStableFamilyIdentity.app H.old).hom ≫ b⟩⟩
  · change o ≫ M.prestable.marks 0 ≫ H.c = o ≫ H.old.prestable.marks t
    apply (cancel_mono b.iso.hom).mp
    rw [Category.assoc,Category.assoc,hb,Category.assoc o,b.marks,
      show M.prestable.marks 0 = _ from Trait.fresh L hx,L.last,he]
  rw [Category.comp_id]
  exact ⟨𝟙 _⟩

end Arc

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
