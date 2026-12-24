import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSubmersionRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualIrreducibleUnmarked
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFreshParameterDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealBadProjection

/-! Stability on the smooth open in the full stable range. -/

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

namespace Submersion

variable {A : Family g (n + 1)} {B : Family g n} {W U : Scheme.{0}}

theorem selected (hr : 2 < 2 * g + n) (A : Family g (n + 1))
    (h : Smooth A.family.prestable.projection) :
    SelectedChart.StaysStable keep A.family := by
  have hg : Smooth (𝟙 _ ≫ A.family.prestable.projection) := by rw [Category.id_comp]; exact h
  have hd := RationalGluing.smooth_open_dimension A.family (𝟙 _)
  rw [Category.id_comp] at hd
  obtain ⟨σ,hσ⟩ := SelectedChart.exists_perm (keep (n := n)) Fin.castSuccEmb
  let T := SelectedChart.relabel A σ
  have hi : ActualMarkedIrreducibleFibres T.family :=
    actualMarkedIrreducibleFibres_of_smooth A.ground A.family
  have hs : SelectedChart.StaysStable Fin.castSuccEmb T.family := by
    by_cases h₀ : g = 0
    · apply SelectedChart.stable_last (Fin.castLEEmb (show 3 ≤ n by omega))
      exact actualSelectedThreeStable T.ground _ T.family hi
    by_cases h₁ : g = 1
    · apply SelectedChart.stable_last (Fin.castLEEmb (show 1 ≤ n by omega))
      exact actualSelectedOneStable T.ground _ T.family (by omega) hi
    apply SelectedChart.stable_last (Fin.castLEEmb (show 0 ≤ n by omega))
    exact forget_all_stable T.ground T.family (by omega) hi _
  have he : Fin.castSuccEmb.trans σ.toEmbedding = keep := Function.Embedding.ext hσ
  rw [← he]
  exact hs

theorem keeps (hr : 2 < 2 * g + n) (u : U ⟶ A.base) [IsOpenImmersion u]
    (h : Smooth (cartesianStableFamily A.family u).prestable.projection) (z : U) :
    Keeps A.family.prestable (u z) := by
  intro K _ _ y hy
  have hi : Set.range y ⊆ Set.range u := by
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (IsLocalRing.closedPoint K), hy]
    exact Set.mem_range_self _
  let x := IsOpenImmersion.lift u y hi
  have he : x ≫ u = y := IsOpenImmersion.lift_fac _ _ _
  rw [← he]
  exact (SelectedChart.at_pullback_iff keep A.family u x).mp
    (selected hr (restrict A u) h K x)

theorem smooth_open (hr : 2 < 2 * g + n) (D : Drop A.family)
    (C : MarkedChartSpan A.ground B.ground D.old B.family W)
    (ha : Chart A) (hb : Chart B) (ht : Etale C.left) (u : U ⟶ A.base) [IsOpenImmersion u]
    (h : Smooth (cartesianStableFamily A.family u).prestable.projection) :
    Smooth (pullback.fst C.left u ≫ C.right) :=
  smooth_restrict D C u ha hb ht (keeps hr u h)

end Submersion

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
