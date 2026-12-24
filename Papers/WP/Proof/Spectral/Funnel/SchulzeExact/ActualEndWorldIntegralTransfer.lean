import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalEndLocalTransport

/-! The integrable diagonal on an embedded cyclic end gives exactly
the same integral over the original fundamental domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.SchulzeExact

/-- A genuinely measured diagonal supported in an original cyclic
cutout transfers to the original whole-surface fundamental domain,
with the exact model integral and no unspecified multiplicity. -/
theorem actual_end_world_integral_of_cyclic_projection
    (H Γ : Subgroup SL(2, ℝ)) (hHΓ : H ≤ Γ)
    [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (V : Set ℍ) (hOpen : IsOpen V)
    (hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (M : OrbitSurface H → ℂ) (F : ℍ → ℂ) (hM : Integrable M (OrbitSurface.area H))
    (hMOff : ∀ q ∉ OrbitSurface.projection H '' V, M q = 0)
    (hFOff : ∀ y : ℍ, OrbitSurface.projection Γ y ∉ OrbitSurface.projection Γ '' V → F y = 0)
    (hInside : ∀ x ∈ V, ∀ y : ℍ, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      F y = M (OrbitSurface.projection H x)) :
    IntegrableOn F (OrbitSurface.fundamentalDomain Γ) ∧
      (∫ x in OrbitSurface.fundamentalDomain Γ,F x) = ∫ q,M q ∂OrbitSurface.area H := by
  let π := OrbitSurface.projection Γ
  let p := OrbitSurface.projection H
  let D := OrbitSurface.fundamentalDomain Γ
  let B := p '' V
  let C := π '' V
  let m := OrbitSurface.area H
  let ν := OrbitSurface.area Γ
  have hB : MeasurableSet B :=
    ((OrbitSurface.isOpenQuotientMap_projection H).isOpenMap V hOpen).measurableSet
  have hC : MeasurableSet C :=
    ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap V hOpen).measurableSet
  have hConst (x y : ℍ) (h : π x = π y) : F x = F y := by
    by_cases hx : π x ∈ C
    · obtain ⟨z,hz,hzx⟩ := hx
      exact (hInside z hz x hzx).trans (hInside z hz y (hzx.trans h)).symm
    · have hy : π y ∉ C := by rwa [← h]
      rw [hFOff x hx,hFOff y hy]
  let Q : OrbitSurface Γ → ℂ := Quotient.lift F (fun x y h => hConst x y (Quotient.sound h))
  have hQ (x : ℍ) : Q (π x) = F x := rfl
  have hQOff (q : OrbitSurface Γ) (hq : q ∉ C) : Q q = 0 := by
    obtain ⟨y,rfl⟩ := (OrbitSurface.isOpenQuotientMap_projection Γ).surjective q
    rw [hQ]
    exact hFOff y hq
  obtain ⟨E,hE,hEμ,_,_⟩ := exists_original_end_bilateral_transport H Γ hHΓ V hOpen hSat hFibre
  have hRead (x : B) : Q (E x : OrbitSurface Γ) = M x.val := by
    obtain ⟨z,hz,hzp⟩ := x.property
    rw [hE x,← hzp,SubgroupLoops.inclusion_projection,hQ]
    exact hInside z hz z rfl
  have hReadFn : (Q ∘ (Subtype.val : C → OrbitSurface Γ)) ∘ E =
      M ∘ (Subtype.val : B → OrbitSurface H) := funext hRead
  have hModel : Integrable (fun x : B => M x.val) (m.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hB).mp hM.integrableOn
  have hInt : IntegrableOn Q C ν := by
    apply (integrableOn_iff_comap_subtypeVal hC).mpr
    apply (hEμ.integrable_comp_emb E.measurableEmbedding).mp
    rwa [hReadFn]
  have hModelIndicator : B.indicator M = M := by
    ext z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz,hMOff z hz]
  have hOrigIndicator : C.indicator Q = Q := by
    ext z
    by_cases hz : z ∈ C
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz,hQOff z hz]
  have hQInt : Integrable Q ν := hOrigIndicator ▸ hInt.integrable_indicator hC
  have hFD : MeasurePreserving π (volume.restrict D) ν :=
    ⟨OrbitSurface.measurable_projection Γ,
      (OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ)).symm⟩
  have hRaw : F = Q ∘ π := funext fun x => (hQ x).symm
  refine ⟨hRaw.symm ▸ hFD.integrable_comp_of_integrable hQInt,?_⟩
  calc
    _ = ∫ q,Q q ∂ν := by
      have hMem : AEStronglyMeasurable Q (Measure.map π (volume.restrict D)) :=
        (hFD.map_eq.symm ▸ hQInt).aestronglyMeasurable
      have hMap := (integral_map hFD.measurable.aemeasurable hMem).symm
      rw [hFD.map_eq] at hMap
      rw [hRaw]
      exact hMap
    _ = ∫ q in C,Q q ∂ν := by rw [← integral_indicator hC,hOrigIndicator]
    _ = ∫ x : C,Q x.val ∂ν.comap Subtype.val := (integral_subtype_comap hC Q).symm
    _ = ∫ x : B,M x.val ∂m.comap Subtype.val := by
      rw [← hEμ.integral_comp E.measurableEmbedding]
      exact integral_congr_ae (Eventually.of_forall hRead)
    _ = ∫ q in B,M q ∂m := integral_subtype_comap hB M
    _ = _ := by rw [← integral_indicator hB,hModelIndicator]

end WP.V5.Spectral.SchulzeExact
