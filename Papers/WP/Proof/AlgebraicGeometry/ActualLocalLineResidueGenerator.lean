import Papers.WP.Proof.AlgebraicGeometry.ActualUnitSectionGeneratorLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorLine
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! A genuine section of an original locally framed line over a local
affine base generates as soon as its actual closed-fibre section does. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R]
private abbrev k := IsLocalRing.ResidueField R
private abbrev X := Spec (CommRingCat.of R)
private abbrev f := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))

/-- A genuine global scalar on a local affine scheme is a unit if its
original residue section is a unit. -/
theorem actualLocalAffineUnit_of_residueAppTop (a : Γ(X (R := R), ⊤))
    (h : IsUnit ((f (R := R)).appTop a)) : IsUnit a := by
  let e := Scheme.ΓSpecIso (CommRingCat.of R)
  let e₀ := Scheme.ΓSpecIso (CommRingCat.of (k (R := R)))
  have h₀ : e₀.hom ((f (R := R)).appTop a) = IsLocalRing.residue R (e.hom a) :=
    ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (IsLocalRing.residue R))) a
  have hu := (h.map e₀.hom.hom)
  change IsUnit (e₀.hom ((f (R := R)).appTop a)) at hu
  rw [h₀] at hu
  have hr : IsUnit (e.hom a) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hu.ne_zero
  have hi : e.inv (e.hom a) = a := ConcreteCategory.congr_hom e.hom_inv_id a
  exact hi ▸ hr.map e.inv.hom

/-- A whole actual line section over a framed local affine scheme is a
true generator when the pulled-back original closed-fibre section is. -/
theorem actualLocalFramedUnitSection_isIso_of_residueGenerator
    {M : (X (R := R)).Modules} (e : M ≅ unit (X (R := R))) (t : unit (X (R := R)) ⟶ M)
    [IsIso (actualMarkedLinePullSection (f (R := R)) t)] : IsIso t := by
  let v := f (R := R)
  let E := unitPullbackIso v
  let P := Scheme.Modules.pullback v
  let b := E.inv ≫ P.map (t ≫ e.hom) ≫ E.hom
  let : IsIso b := by
    have hb : b = actualMarkedLinePullSection v t ≫ P.map e.hom ≫ E.hom := by
      change E.inv ≫ P.map (t ≫ e.hom) ≫ E.hom = (E.inv ≫ P.map t) ≫ P.map e.hom ≫ E.hom
      simp only [P.map_comp, Category.assoc]
    rw [hb]
    infer_instance
  have hResidue : IsUnit (v.appTop (unitCoefficient (t ≫ e.hom))) := by
    rw [← unitCoefficient_pullback]
    exact (unitIsoCoefficient (asIso b)).isUnit
  have hUnit : IsUnit (unitCoefficient (t ≫ e.hom)) :=
    actualLocalAffineUnit_of_residueAppTop _ hResidue
  have hComp := actualUnitEndomorphism_isIso_of_coefficient_unit (t ≫ e.hom) hUnit
  exact IsIso.of_isIso_comp_right t e.hom

/-- Pulling back the original positive marked Cartier line to a local
base scheme yields a genuine whole-scheme unit frame. -/
theorem actualLocalSingleMarkDivisorLine_pullback_hasFrame {S : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g n) (i : Fin n) (v : X (R := R) ⟶ F.prestable.curve) :
    Nonempty ((Scheme.Modules.pullback v).obj (actualSingleMarkDivisorLine F i) ≅
      unit (X (R := R))) := by
  let x := IsLocalRing.closedPoint R
  let M := actualSingleMarkDivisorLine F i
  obtain ⟨U, hx, ⟨e⟩⟩ := actualSingleMarkDivisorLine_locallyTrivial_over_any_base F i (v x)
  have hTop : v ⁻¹ᵁ U.val = ⊤ := (IsLocalRing.closedPoint_mem_iff (v ⁻¹ᵁ U.val)).mp hx
  have hRange : Set.range v ⊆ Set.range U.val.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨u,rfl⟩
    change u ∈ v ⁻¹ᵁ U.val
    rw [hTop]
    trivial
  let l := IsOpenImmersion.lift U.val.ι v hRange
  have hl : l ≫ U.val.ι = v := IsOpenImmersion.lift_fac _ _ _
  let E := ((Scheme.Modules.restrictFunctorIsoPullback U.val.ι).app M).symm ≪≫ e
  let c := (Scheme.Modules.pullbackComp l U.val.ι).app M ≪≫ (Scheme.Modules.pullbackCongr hl).app M
  exact ⟨c.symm ≪≫ (Scheme.Modules.pullback l).mapIso E ≪≫ unitPullbackIso l⟩

end WP.AlgebraicGeometry.MarkedCurves
