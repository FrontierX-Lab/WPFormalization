import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNestedDivisor

/-! On any open where the two ideals coincide their canonical comparison is invertible. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.SectionConormal
open AlgebraicGeometry.Scheme.IdealSheafData
open TopologicalSpace

namespace Divisor

variable {B D X Y : Scheme.{0}}
    {σ : B ⟶ X} {τ : D ⟶ X} [IsClosedImmersion σ] [IsClosedImmersion τ]
    (h : σ.ker ≤ τ.ker)

variable (j : Y ⟶ X) [IsOpenImmersion j]

omit [IsClosedImmersion τ] in
theorem restriction_commutes :
    (Scheme.Modules.restrictFunctor j).map (mapIdeal h) ≫ chartInclusion τ j =
      chartInclusion σ j := by
  rw [chartInclusion, chartInclusion, ← Category.assoc, ← Functor.map_comp, mapIdeal_inclusion]

theorem bijective (he : σ.ker.comap j = τ.ker.comap j) (U : Y.affineOpens) :
    Function.Bijective (((Scheme.Modules.restrictFunctor j).map (mapIdeal h)).app U.val) := by
  have hval (a : Γ(chartIdeal σ j, U.val)) :
      (chartInclusion τ j).app U.val
        (((Scheme.Modules.restrictFunctor j).map (mapIdeal h)).app U.val a) =
          (chartInclusion σ j).app U.val a :=
    congrArg (fun f : chartIdeal σ j ⟶ unit Y => f.app U.val a) (restriction_commutes h j)
  constructor
  · intro a b hab
    apply chartInclusion_injective σ j U.val
    rw [← hval, ← hval, hab]
  · intro b
    have hb : (chartInclusion τ j).app U.val b ∈ Set.range ((chartInclusion σ j).app U.val) := by
      rw [chartInclusion_range σ j U, he, ← chartInclusion_range τ j U]
      exact Set.mem_range_self _
    obtain ⟨a,ha⟩ := hb
    exact ⟨a, chartInclusion_injective τ j U.val ((hval a).trans ha)⟩

theorem restrict_iso (he : σ.ker.comap j = τ.ker.comap j) :
    IsIso ((Scheme.Modules.restrictFunctor j).map (mapIdeal h)) := by
  let a := (Scheme.Modules.restrictFunctor j).map (mapIdeal h)
  have hi : IsIso ((SheafOfModules.toSheaf Y.ringCatSheaf).map a) := by
    have hb : Opens.IsBasis (Set.range (fun U : Y.affineOpens => U.1)) := by
      convert Y.isBasis_affineOpens using 1
      ext U
      simp
    apply TopCat.Sheaf.isIso_iff_isIso_basis hb
    intro U
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (bijective h j he U)
  have hP : IsIso ((Scheme.Modules.toPresheaf Y).map a) := by
    change IsIso ((sheafToPresheaf _ AddCommGrpCat).map
      ((SheafOfModules.toSheaf _).map a))
    infer_instance
  exact isIso_of_reflects_iso a (Scheme.Modules.toPresheaf Y)

theorem pull_iso (he : σ.ker.comap j = τ.ker.comap j) :
    IsIso ((Scheme.Modules.pullback j).map (mapIdeal h)) :=
  (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback j) (mapIdeal h)).mp
    (restrict_iso h j he)

end Divisor

end WP.AlgebraicGeometry.MarkedCurves.Deligne
