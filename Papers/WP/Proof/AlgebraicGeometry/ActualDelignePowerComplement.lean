import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePowerInFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualSectionIdealComplement

/-! Power coefficients off a genuine closed section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite
open scoped DirectSum

namespace Coefficients

variable {X : Scheme.{0}} {M N : X.Modules} {ι : Type} (O : ι → X.Opens)

variable (F : Frames M O) (G : Frames N O) (a : M ⟶ N)

local notation "res" => openCoefficientRestriction

theorem isUnit_of_pullback {U : X.Opens} {i : ι} (hi : U ≤ O i)
    (h : IsIso ((Scheme.Modules.pullback U.ι).map a)) :
    IsUnit (res hi (value O F G a i)) := by
  have h₁ := (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback U.ι) a).mpr h
  have h₂ := (NatIso.isIso_map_iff (Scheme.Modules.overFunctorEquiv U) a).mpr h₁
  change IsIso ((Scheme.Modules.overEquiv U).functor.map
    ((SheafOfModules.overFunctor X.ringCatSheaf U).map a)) at h₂
  have h₃ := isIso_of_reflects_iso ((SheafOfModules.overFunctor X.ringCatSheaf U).map a)
    (Scheme.Modules.overEquiv U).functor
  let e := (actualOpenFrame_restrict hi (F i)).symm ≪≫
    asIso ((SheafOfModules.overFunctor X.ringCatSheaf U).map a) ≪≫
    actualOpenFrame_restrict hi (G i)
  refine ⟨actualOpenUnitIsoCoefficient e, ?_⟩
  change actualOpenFrameSections (G i) hi (a.app U ((actualOpenFrameSections (F i) hi).symm 1)) =
    res hi (value O F G a i)
  rw [read, LinearEquiv.apply_symm_apply, mul_one]

variable {T : Scheme.{0}} (s : T ⟶ X) [IsClosedImmersion s]

theorem offSection
    (h : ∀ (U : X.Opens), Disjoint (Set.range U.ι) (Set.range s) →
      IsIso ((Scheme.Modules.pullback U.ι).map a)) (i : ι) :
    IsUnit (res (inf_le_right : actualSectionComplement s ⊓ O i ≤ O i) (value O F G a i)) := by
  apply isUnit_of_pullback
  apply h
  apply Set.disjoint_left.mpr
  rintro _ ⟨y,rfl⟩ hz
  exact y.property.1 hz

theorem chart_complement {U : X.Opens} (h : s ⁻¹ᵁ U = ⊤) :
    U ⊔ actualSectionComplement s = ⊤ := by
  apply top_unique
  intro x _
  by_cases hx : x ∈ Set.range s
  · obtain ⟨y,rfl⟩ := hx
    exact Or.inl (show y ∈ s ⁻¹ᵁ U by rw [h]; trivial)
  · exact Or.inr hx

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
