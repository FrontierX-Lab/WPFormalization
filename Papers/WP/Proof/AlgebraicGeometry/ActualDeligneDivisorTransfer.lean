import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNestedDivisorOpen
import Papers.WP.Proof.AlgebraicGeometry.IdealSheafComapProduct

/-! Outside an added divisor the inclusion of the product ideal is an isomorphism. -/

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

theorem pull_off {T : Scheme.{0}} (k : T ⟶ X) [IsClosedImmersion k]
    (he : σ.ker = τ.ker * k.ker) (f : Y ⟶ X) (hf : Disjoint (Set.range f) (Set.range k)) :
    IsIso ((Scheme.Modules.pullback f).map (mapIdeal h)) := by
  let j := (actualSectionComplement k).ι
  have hImage : Set.range f ⊆ Set.range j := by
    rw [Scheme.Opens.range_ι]
    exact fun _ hz hm => Set.disjoint_left.mp hf hz hm
  let l := IsOpenImmersion.lift j f hImage
  have hl : l ≫ j = f := IsOpenImmersion.lift_fac _ _ _
  have ht : k.ker.comap j = ⊤ := by
    rw [← support_eq_bot_iff, support_comap]
    apply SetLike.coe_injective
    simp only [Closeds.coe_preimage, Scheme.Hom.support_ker,
      k.isClosedEmbedding.isClosed_range.closure_eq, Closeds.coe_bot]
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => x.property hx
  have hj : σ.ker.comap j = τ.ker.comap j := by
    rw [he, idealSheafComap_mul, ht]
    exact mul_one _
  have hJ := pull_iso h j hj
  have hL : IsIso ((Scheme.Modules.pullback l).map
      ((Scheme.Modules.pullback j).map (mapIdeal h))) := inferInstance
  exact (NatIso.isIso_map_iff
    (Scheme.Modules.pullbackComp l j ≪≫ Scheme.Modules.pullbackCongr hl) (mapIdeal h)).mp hL

end Divisor

end WP.AlgebraicGeometry.MarkedCurves.Deligne
