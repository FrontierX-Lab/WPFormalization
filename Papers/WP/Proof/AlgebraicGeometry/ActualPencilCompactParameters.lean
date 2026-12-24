import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedEtaleAtlas

/-! Quasi-compactness of each stable pencil model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open PencilGrad PrestableLog

theorem compact_models (hr : 2 < 2 * g + n) (m : ℕ) : CompactSpace ↥(models hr m).base := by
  let A := ordered m g n
  let _ := A.proper
  let _ : CompactSpace ↥(ordered m g n).base :=
    QuasiCompact.compactSpace_of_compactSpace A.down
  let _ : IsNoetherian (ordered m g n).base := ⟨⟩
  let s := (pointedOpen m g n).ι
  let t := (locus (Pointed.prestable m g n) (pointedMap m g n) hr).ι
  change CompactSpace ↥(locus (Pointed.prestable m g n) (pointedMap m g n) hr).toScheme
  exact (t ≫ s).isOpenEmbedding.isEmbedding.isInducing.noetherianSpace.compactSpace

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
