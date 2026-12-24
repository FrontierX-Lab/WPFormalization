import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCoordinateAutomorphismGroup
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointRepresentableDiagonal

/-! The actual finite marked stabilizer in genus one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Every original stable one-pointed genus-one family over a complex scheme
has a finite, formally unramified group scheme representing its group-valued
marked automorphism presheaf, including on nilpotent tests. -/
theorem exists_actualStableOnePoint_finiteAutomorphismGroup {S : Scheme.{0}}
    (F : StableMarkedCurveFamily S 1 1) (p : S ⟶ Spec (CommRingCat.of ℂ)) :
    ∃ (Y : Over S) (E : (actualStableMarkedIsomorphismFppfSheaf F F).obj.RepresentableBy Y),
      (letI := actualStableMarkedAutomorphismRepresentative_group F Y E
       Nonempty (yonedaGrpObj (Over.mk Y.hom) ≅ actualStableMarkedAutomorphismGroupPresheaf F)) ∧
      IsFinite Y.hom ∧ FormallyUnramified Y.hom ∧
      ∀ {T₀ T : Scheme.{0}} (i : T₀ ⟶ T) [IsClosedImmersion i], IsNilpotent i.ker →
        ∀ b : T ⟶ S, Function.Injective
          (fun a : cartesianStableFamily F b ⟶ cartesianStableFamily F b ↦
            (cartesianStableFamilyFunctor i).map a) := by
  obtain ⟨Y, ⟨E⟩, hFinite, hUnramified⟩ :=
    exists_actualStableOnePoint_finite_formallyUnramified_fppfDiagonal F F p
  let : FormallyUnramified Y.hom := hUnramified
  refine ⟨Y, E, ⟨actualStableMarkedAutomorphismRepresentative_yonedaGrpIso F Y E⟩,
    hFinite, hUnramified, ?_⟩
  intro T₀ T i _ hi b
  exact actualStableMarkedCartesianRestriction_injective_of_formallyUnramified F F Y E i hi b

end WP.AlgebraicGeometry.MarkedCurves
