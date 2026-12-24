import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSubmersionChart
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalUniversalExtraMark

/-! On the unchanged curve the last marking varies in the relative smooth open. -/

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

open MarkedChartSpan.Nodal

theorem parameter_smooth {T : Scheme.{0}} (F : StableMarkedCurveFamily T g n) :
    Smooth (NodalFreshMark.base F) := by
  let p := F.prestable.projection
  let _ : LocallyOfFinitePresentation p := F.prestable.lfp
  let t := NodalFreshMark.point F
  have hi : Set.range t ⊆ Set.range p.smoothLocus.ι := by
    rintro _ ⟨x,rfl⟩
    rw [Scheme.Opens.range_ι]
    exact x.property.1
  let j := IsOpenImmersion.lift p.smoothLocus.ι t hi
  let _ : IsOpenImmersion j := inferInstance
  change Smooth (t ≫ p)
  rw [← IsOpenImmersion.lift_fac p.smoothLocus.ι t hi, Category.assoc]
  let _ := smoothLocus_openRestriction_smooth p
  exact inferInstanceAs (Smooth (j ≫ p.smoothLocus.ι ≫ p))

variable {A : Family g (n + 1)} {B : Family g n}
    (ha : Chart A) (hb : Chart B)
    (hs : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb A.family))
    {W : Scheme.{0}} (C : MarkedChartSpan A.ground B.ground
      (actualStableSelectedMarks Fin.castSuccEmb A.family hs) B.family W)

include ha in
theorem smooth_universal (hc : C.Universal) : Smooth C.right := by
  let E := withExtra A.family B.family hs C
  have he : E.Universal := universal_withExtra A.family B.family hs C hc
  have ht : Etale (newParameter A.family B.family hs C) :=
    ha.etale (SelectedChart.extend B) E.flip (E.universal_flip he)
  rw [← newParameter_base A.family B.family hs C]
  let _ := parameter_smooth B.family
  infer_instance

include ha hb in
theorem smooth_chart (ht : Etale C.left) : Smooth C.right := by
  let X : Family g n := ⟨A.base, A.noetherian, A.ground,
    actualStableSelectedMarks Fin.castSuccEmb A.family hs⟩
  obtain ⟨W', E, he, he'⟩ := hb X
  obtain ⟨u, ⟨h₁,h₂,_⟩, _⟩ := he C
  let _ : Etale (u ≫ E.left) := h₁.symm ▸ ht
  let _ : Etale u := Etale.of_comp u E.left
  let _ : Smooth E.right := smooth_universal ha hs E he
  rw [← h₂]
  infer_instance

end Submersion

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
