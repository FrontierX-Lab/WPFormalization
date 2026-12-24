import Papers.WP.Proof.Geometry.ActualSingleKernelComparisonFrames
import Papers.WP.Proof.Geometry.ModuleHomUnitPullback
import Mathlib.Algebra.Group.Units.Equiv

/-! Comparison of actual Cartier ideals in their regular principal
module frames, with no flatness assumption on the base morphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The original pulled scalar module endomorphism has the pulled
coefficient on the whole actual scheme. -/
theorem unitCoefficient_pullback {X Y : Scheme.{0}} (f : Y ⟶ X) (a : unit X ⟶ unit X) :
    unitCoefficient ((unitPullbackIso f).inv ≫ (Scheme.Modules.pullback f).map a ≫
      (unitPullbackIso f).hom) = f.appTop (unitCoefficient a) := by
  let P := Scheme.Modules.pullback f
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let u := unitPullbackIso f
  let t := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have hu : adj.homEquiv _ _ u.hom = t := Equiv.apply_symm_apply _ _
  have ha : adj.homEquiv _ _ (P.map a ≫ u.hom) = a ≫ t := by
    rw [Adjunction.homEquiv_naturality_left, hu]
  have hh := unitAdjunction_top f (unit Y) (a ≫ t)
  have ha' : (adj.homEquiv _ _).symm (a ≫ t) = P.map a ≫ u.hom :=
    ((adj.homEquiv _ _).eq_symm_apply).mpr ha |>.symm
  rw [ha'] at hh
  change unitCoefficient (u.inv ≫ (P.map a ≫ u.hom)) = _
  exact hh

private theorem isIso_unit_of_coefficient_unit {X : Scheme.{0}} (a : unit X ⟶ unit X)
    (h : IsUnit (unitCoefficient a)) : IsIso a := by
  let F := Scheme.Modules.toPresheaf X
  have hF : IsIso (F.map a) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro U
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    obtain ⟨u,hu⟩ := h
    let r := X.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
    let u' : Γ(X, U.unop)ˣ := u.map r.hom
    have h' : Function.Bijective ((· * (u' : Γ(X, U.unop))) : Γ(X, U.unop) → Γ(X, U.unop)) :=
      u'.mulRight_bijective
    change Function.Bijective (a.app U.unop)
    have he : (a.app U.unop : Γ(X, U.unop) → Γ(X, U.unop)) =
        ((· * (u' : Γ(X, U.unop))) : Γ(X, U.unop) → Γ(X, U.unop)) := by
      funext x
      rw [unitMapValue, ← hu]
      rfl
    rw [he]
    exact h'
  exact isIso_of_reflects_iso a F

set_option maxHeartbeats 900000 in
-- The full Betá expression is reduced in the two original scheme module frames.
/-- The canonical ideal comparison is invertible whenever in actual
principal frames the pulled generator and the regular target generator
give the same ideal. -/
theorem cartierBeta_isIso_of_unit_frames
    {B X D Y : Scheme.{0}} (σ : B ⟶ X) (τ : D ⟶ Y) (f : Y ⟶ X) (g : D ⟶ B)
    (h : τ ≫ f = g ≫ σ) (a : unit X ≅ ideal σ) (b : unit Y ≅ ideal τ)
    (hSpan : Ideal.span {f.appTop (unitCoefficient (a.hom ≫ inclusion σ))} =
      Ideal.span {unitCoefficient (b.hom ≫ inclusion τ)})
    (hRegular : IsRegular (unitCoefficient (b.hom ≫ inclusion τ))) :
    IsIso (beta σ τ f g h) := by
  let P := Scheme.Modules.pullback f
  let u := unitPullbackIso f
  let E := u.symm ≪≫ P.mapIso a
  let m : unit Y ⟶ unit Y := E.hom ≫ beta σ τ f g h ≫ b.inv
  have hFactor : m ≫ (b.hom ≫ inclusion τ) =
      u.inv ≫ P.map (a.hom ≫ inclusion σ) ≫ u.hom := by
    have hi := beta_inclusion σ τ f g h
    change beta σ τ f g h ≫ inclusion τ =
      P.map (inclusion σ) ≫ u.hom at hi
    simp only [m,E,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,
      Category.assoc,Iso.inv_hom_id_assoc,hi,Functor.map_comp]
  let c := unitCoefficient m
  let v := unitCoefficient (b.hom ≫ inclusion τ)
  let r := f.appTop (unitCoefficient (a.hom ≫ inclusion σ))
  have hc : c * v = r := by
    have hh := congrArg unitCoefficient hFactor
    rw [unitCoefficient_comp, unitCoefficient_pullback] at hh
    exact hh
  have hv : v ∈ Ideal.span {r} := hSpan.symm ▸ Ideal.subset_span (Set.mem_singleton v)
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp hv
  have hOne : c * d = 1 := by
    apply hRegular.left
    change v * (c * d) = v * 1
    rw [mul_one]
    calc
      v * (c * d) = (c * v) * d := by ring
      _ = v := by rw [hc]; exact hd.symm
  have hIsUnit : IsUnit c := isUnit_iff_exists_inv.mpr ⟨d,hOne⟩
  have hM := isIso_unit_of_coefficient_unit m hIsUnit
  have hRest : IsIso (beta σ τ f g h ≫ b.inv) := IsIso.of_isIso_comp_left E.hom _
  exact IsIso.of_isIso_comp_right _ b.inv

end WP.AlgebraicGeometry.MarkedCurves
