import Papers.WP.Proof.Geometry.CuspOpeningLeafPieces
import Papers.WP.Proof.Geometry.CuspOpeningNativeWedge
import Papers.WP.Proof.Geometry.ClosedConvexGeodesicDomainBoundary

/-! The original closed tiles can be used for pointwise pasting,
and their strict interiors for the very same area and energy integrals.
Each seam is contained in one of the actual geodesic lines. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.CuspOpening
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicGaussBonnet

theorem closed_native_opening_wedge_ae_eq {d : ℝ} (hd : 0 < d)
    (hDR : d*openingAxisRadius d ≤ 1/4) :
    (fun z : ℍ => (z.re,z.im)) ⁻¹' openingClosedRetainedWedge d =ᵐ[volume] nativeOpeningWedge d := by
  let C := (fun z : ℍ => (z.re,z.im)) ⁻¹' openingClosedRetainedWedge d
  let W := nativeOpeningWedge d
  let S₀ : Set ℍ := {z | z.re = 0}
  let S₁ : Set ℍ := {z | (z.re - (-(1/(2*d))))^2+z.im^2 = (1/(2*d))^2}
  let S₂ : Set ℍ := {z | (z.re - 1/2)^2+z.im^2 = openingAxisRadius d^2}
  have hS₀ : volume S₀ = 0 := volume_vertical_line 0
  have hS₁ : volume S₁ = 0 := volume_semicircle (-(1/(2*d))) (1/(2*d)) (by positivity)
  have hS₂ : volume S₂ = 0 := volume_semicircle (1/2) _ (openingAxisRadius_pos hd).le
  have hsub : C \ W ⊆ (S₀ ∪ S₁) ∪ S₂ := by
    intro z hz
    have hx₁ : -wedgeWidth d z.im ≤ z.re := hz.1.2.1.1
    have hx₂ : z.re ≤ 0 := hz.1.2.1.2
    have hyR : z.im ≤ openingAxisRadius d := hz.1.1.2
    have hA : (z.re-1/2)^2+z.im^2 ≤ openingAxisRadius d^2 := hz.1.2.2
    have hxPos : 0 < (z.re-1/2)^2 := sq_pos_of_ne_zero (by linarith)
    have hY : z.im < openingAxisRadius d :=
      (sq_lt_sq₀ z.im_pos.le (openingAxisRadius_pos hd).le).mp (by linarith)
    by_cases hx : z.re = 0
    · exact Or.inl (Or.inl hx)
    by_cases hw : z.re = -wedgeWidth d z.im
    · left
      right
      have hdy : d*z.im ≤ 1/4 := (mul_le_mul_of_nonneg_left hyR hd.le).trans hDR
      have hC := wedgeWidth_circle hd z.im_pos.le hdy
      change (z.re - (-(1/(2*d))))^2 + z.im^2 = (1/(2*d))^2
      rw [hw]
      field_simp [hd.ne']
      nlinarith only [congrArg (fun t : ℝ => 4 * d * t) hC]
    · by_cases hAx : (z.re-1/2)^2+z.im^2 = openingAxisRadius d^2
      · exact Or.inr hAx
      · exact (hz.2 ⟨⟨⟨z.im_pos,hY⟩,lt_of_le_of_ne hx₁ (Ne.symm hw),lt_of_le_of_ne hx₂ hx⟩,
          lt_of_le_of_ne hA hAx⟩).elim
  have hNull : volume (C \ W) = 0 := measure_mono_null hsub (measure_union_null (measure_union_null hS₀ hS₁) hS₂)
  apply (ae_le_set.mpr hNull).antisymm
  have hw : W ⊆ C := fun _ hz => openingRetainedWedge_subset_closed d hz
  exact hw.eventuallySubset

/-- Ordinary geodesic polygon edges have zero area, including vertices
at any finite number of nonsmooth corners. -/
theorem native_opening_polygon_interior_ae_eq (C : Set ℍ) (hC : IsClosed C)
    {I : Type*} [Countable I] (A : I → SL(2,ℝ))
    (hSides : frontier C ⊆ ⋃ i, range (conjugateAxis (A i))) :
    C =ᵐ[volume] interior C := by
  have he : C \ interior C = frontier C := by rw [frontier,hC.closure_eq]
  apply (ae_le_set.mpr ?_).antisymm interior_subset.eventuallySubset
  rw [he]
  exact measure_mono_null hSides (measure_iUnion_null fun i =>
    ConvexDomain.volume_conjugateAxis (A i))

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]

/-- Removing the null sides before or after taking all deck translates
gives the same almost-everywhere cover on the actual upper half-plane. -/
theorem actual_opening_ae_replace_projected_pieces {I : Type*} [Countable I]
    (C S : I → Set ℍ) (hS : ∀ i, C i =ᵐ[volume] S i) :
    ∀ᵐ z : ℍ ∂volume, OrbitSurface.projection Γ z ∈ (⋃ i, OrbitSurface.projection Γ '' C i) →
      OrbitSurface.projection Γ z ∈ ⋃ i, OrbitSurface.projection Γ '' S i := by
  have hAll : ∀ᵐ z : ℍ ∂volume, ∀ (i : I) (γ : Γ), (γ • z ∈ C i) = (γ • z ∈ S i) := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro γ
    exact (OrbitSurface.measurePreserving_action Γ γ).quasiMeasurePreserving.ae (hS i)
  filter_upwards [hAll] with z hz h
  obtain ⟨i,x,hx,hxz⟩ := mem_iUnion.mp h
  obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff Γ z x).mp hxz.symm
  have hCx : γ • z ∈ C i := hγ.symm ▸ hx
  exact mem_iUnion.mpr ⟨i,γ • z,(hz i γ).mp hCx,OrbitSurface.projection_smul Γ γ z⟩

/-- A closed geometric covering of the core gives its a.e. open tile
coverage under the native quotient area. -/
theorem actual_opening_quotient_area_ae_open_cover [IsCancelSMul Γ ℍ]
    {I : Type*} [Countable I] (C S : I → Set ℍ)
    (hS : ∀ i, IsOpen (S i)) (hSame : ∀ i, C i =ᵐ[volume] S i)
    (K : Set (OrbitSurface Γ)) (hK : MeasurableSet K)
    (hCover : K ⊆ ⋃ i, OrbitSurface.projection Γ '' C i) :
    ∀ᵐ q ∂ OrbitSurface.area Γ, q ∈ K →
      q ∈ ⋃ i, OrbitSurface.projection Γ '' S i := by
  let D := OrbitSurface.fundamentalDomain Γ
  let R := ⋃ i, OrbitSurface.projection Γ '' S i
  have hR : IsOpen R := isOpen_iUnion fun i =>
    (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ (hS i)
  have hMeas : MeasurableSet {q : OrbitSurface Γ | q ∈ K → q ∈ R} := by
    rw [show {q : OrbitSurface Γ | q ∈ K → q ∈ R} = Kᶜ ∪ R by
      ext q
      simp only [mem_ofPred_eq,mem_union,mem_compl_iff,imp_iff_not_or]]
    exact hK.compl.union hR.measurableSet
  change ∀ᵐ q ∂Measure.map (OrbitSurface.projection Γ) (volume.restrict D), q ∈ K → q ∈ R
  rw [ae_map_iff (OrbitSurface.measurable_projection Γ).aemeasurable hMeas]
  apply ae_restrict_of_ae
  filter_upwards [actual_opening_ae_replace_projected_pieces Γ C S hSame] with z hz hzK
  exact hz (hCover hzK)

end WP.V5.CuspOpening
