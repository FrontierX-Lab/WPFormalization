import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalCanonicalCotangentLine
import Papers.WP.Proof.AlgebraicGeometry.AffineDiagonalRelativeCotangent

/-! The whole actual universal cotangent reduces to the original conormal on every unchanged chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
  {g : ℕ} (F : StableMarkedCurveFamily S g 0)

private abbrev C := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev W := pullback (p F) (p F)
private abbrev q := pullback.snd (p F) (p F)
private abbrev E := stableUnpointedUniversalDiagonalProj F
private abbrev c := stableUnpointedUniversalDiagonalProj_toProduct F
private abbrev m := stableUnpointedUniversalCanonicalMark F

/-- The actual canonical cotangent agrees with the original local conormal
on any Cartesian open curve chart on which its original contraction is an isomorphism. -/
def actualUniversalCotangent_unchangedChartIso {T Z : Scheme.{0}}
    (v : T ⟶ C F) [IsOpenImmersion v] (j : Z ⟶ W F) [IsOpenImmersion j]
    (n : Z ⟶ T) (s : T ⟶ Z) (hs : s ≫ n = 𝟙 T)
    (hbase : j ≫ q F = n ≫ v) (hmark : s ≫ j = v ≫ pullback.diagonal (p F))
    [IsIso (pullback.snd (c F) j)] :
    (Scheme.Modules.pullback v).obj (stableUnpointedUniversalCanonicalCotangent F) ≅ conormal s := by
  let jE := pullback.fst (c F) j
  let jZ := pullback.snd (c F) j
  let qE := stableUnpointedUniversalDiagonalProj_toNewPoint F
  let t : T ⟶ pullback (c F) j := pullback.lift (v ≫ m F) s (by
    rw [Category.assoc, stableUnpointedUniversalCanonicalMark_contracts, hmark])
  have htE : t ≫ jE = v ≫ m F := pullback.lift_fst _ _ _
  have htZ : t ≫ jZ = s := pullback.lift_snd _ _ _
  have htS : t ≫ (jZ ≫ n) = 𝟙 T := by rw [← Category.assoc, htZ, hs]
  have hground : jE ≫ qE = (jZ ≫ n) ≫ v := by
    change jE ≫ c F ≫ q F = _
    rw [← Category.assoc, pullback.condition, Category.assoc, hbase, ← Category.assoc]
  have hCart : IsPullback t v jE (m F) := BaseChange.sectionChart_isPullback qE (m F)
    (stableUnpointedUniversalCanonicalMark_section F) (jZ ≫ n) t htS v jE hground htE
  let : IsClosedImmersion (m F) := stableUnpointedUniversalCanonicalMark_isClosedImmersion F
  let : IsClosedImmersion t := MorphismProperty.of_isPullback (P := @IsClosedImmersion) hCart.flip inferInstance
  have hjZ : IsIso jZ := inferInstanceAs (IsIso (pullback.snd (c F) j))
  have htZ' : t ≫ jZ = 𝟙 T ≫ s := htZ.trans (Category.id_comp _).symm
  have htCart : IsPullback t (𝟙 T) jZ s := IsPullback.of_vert_isIso ⟨htZ'⟩
  have hs' : t ≫ jZ = s := htZ
  let : IsClosedImmersion s := hs' ▸ inferInstanceAs (IsClosedImmersion (t ≫ jZ))
  let α := conormalMap (m F) t jE v htE
  have hα : IsIso α := BaseChange.openConormalMap_isIso _ _ _ _ htE hCart
  let β := conormalMap s t jZ (𝟙 T) htZ'
  have hβ : IsIso β := BaseChange.openConormalMap_isIso _ _ _ _ htZ' htCart
  exact @asIso _ _ _ _ α hα ≪≫ (@asIso _ _ _ _ β hβ).symm ≪≫ (Scheme.Modules.pullbackId T).app _

end WP.AlgebraicGeometry.MarkedCurves
