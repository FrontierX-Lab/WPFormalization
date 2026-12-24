import Papers.WP.Proof.Geometry.CuspOpeningNativeWedge
import Papers.WP.Proof.Geometry.CuspOpeningTileCosts
import Papers.WP.Proof.Geometry.ActualGlobalTrialEnergy.FiniteSaturatedEnergyCover
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualWholeWeakDensity
import Papers.WP.Proof.Geometry.ActualWeakGradient.FiniteLinearSupport

/-! Finite tile assembly for the actual opening construction. Borel
interiors use injective native projection, and the omitted geodesic
seams have no area. The constant function on the removed funnel
contributes no weak energy. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology BigOperators

namespace WP.V5.CuspOpening
open WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

private abbrev weakPieceDensity (gx gy : Plane → ℂ) (z : ℍ) : ℝ≥0∞ :=
  ENNReal.ofReal (z.im^2 * (‖gx (z.re,z.im)‖^2 + ‖gy (z.re,z.im)‖^2))

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem injectiveOn_opening_piece_union {I : Type*} (S : I → Set ℍ)
    (hInj : ∀ i, InjOn (OrbitSurface.projection Γ) (S i))
    (hDis : Pairwise fun i j => Disjoint (OrbitSurface.projection Γ '' S i)
      (OrbitSurface.projection Γ '' S j)) :
    InjOn (OrbitSurface.projection Γ) (⋃ i, S i) := by
  intro z hz w hw hEq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp hw
  by_cases h : i = j
  · subst j
    exact hInj i hi hj hEq
  · exfalso
    exact Set.disjoint_left.mp (hDis h)
      ⟨z,hi,rfl⟩ ⟨w,hj,hEq.symm⟩

private theorem actual_opening_disjoint_old_energy {I : Type*} [Fintype I]
    (S : I → Set ℍ) (hS : ∀ i, MeasurableSet (S i))
    (hInj : ∀ i, InjOn (OrbitSurface.projection Γ) (S i))
    (hDis : Pairwise fun i j => Disjoint (OrbitSurface.projection Γ '' S i)
      (OrbitSurface.projection Γ '' S j))
    (u : OrbitSurface Γ → ℂ) (gx gy : Plane → ℂ) (hU : IsWeakGradient Γ u gx gy)
    (hInv : ∀ γ : Γ, ∀ᵐ z : ℍ ∂volume, weakPieceDensity gx gy (γ • z) = weakPieceDensity gx gy z) :
    (∑ i, actualWeakPieceEnergy (S i) gx gy) ≤ gradientEnergy Γ gx gy := by
  have hDis' : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun p hi hj => Set.disjoint_left.mp (hDis hij)
      ⟨p,hi,rfl⟩ ⟨p,hj,rfl⟩
  let ρ (z : ℍ) := ENNReal.ofReal
    (z.im^2*(‖gx (z.re,z.im)‖^2 + ‖gy (z.re,z.im)‖^2))
  have h := actual_injective_lintegral_le_fundamentalDomain Γ (⋃ i, S i)
    (MeasurableSet.iUnion hS) (injectiveOn_opening_piece_union Γ S hInj hDis) ρ
    (actual_whole_weak_density_aemeasurable Γ u gx gy hU)
    hInv
  rwa [lintegral_iUnion hS hDis',tsum_fintype] at h

/-- Finite actual tiles account for the entire energy of a glued
quotient function when the uncovered part is an open constant region
up to a null set. -/
private theorem actual_opening_energy_covered_by_tiles {I : Type*} [Fintype I]
    (S : I → Set ℍ) (hS : ∀ i, MeasurableSet (S i))
    (hInj : ∀ i, InjOn (OrbitSurface.projection Γ) (S i))
    (u : OrbitSurface Γ → ℂ) (gx gy : Plane → ℂ) (hU : IsWeakGradient Γ u gx gy)
    (hInv : ∀ γ : Γ, ∀ᵐ z : ℍ ∂volume, weakPieceDensity gx gy (γ • z) = weakPieceDensity gx gy z)
    (E : Set Plane) (hE : IsOpen E) (hEU : E ⊆ upperPlane)
    (c : ℂ) (hConst : EqOn (planeLift Γ u) (fun _ => c) E)
    (hCover : ∀ᵐ z : ℍ ∂volume, (z.re,z.im) ∈ E ∨
      z ∈ ⋃ i, OrbitSurface.projection Γ ⁻¹' (OrbitSurface.projection Γ '' S i)) :
    gradientEnergy Γ gx gy ≤ ∑ i, actualWeakPieceEnergy (S i) gx gy := by
  let D := (fun z : ℍ => (z.re,z.im)) ⁻¹' E
  let C := D ∪ ⋃ i, OrbitSurface.projection Γ ⁻¹' (OrbitSurface.projection Γ '' S i)
  let ρ (z : ℍ) := ENNReal.ofReal
    (z.im^2*(‖gx (z.re,z.im)‖^2 + ‖gy (z.re,z.im)‖^2))
  have hD : MeasurableSet D := hE.measurableSet.preimage
    (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im).measurable
  have hC : MeasurableSet C := hD.union (MeasurableSet.iUnion
    (fun i => actual_quotient_saturation_measurable Γ (S i) (hS i)))
  have hBudget := finite_saturated_FD_energy_cover Γ C D hC hD S hS hInj Subset.rfl ρ
    (actual_whole_weak_density_aemeasurable Γ u gx gy hU)
    hInv
  have hInt : OrbitSurface.fundamentalDomain Γ ∩ C =ᵐ[volume]
      OrbitSurface.fundamentalDomain Γ := by
    filter_upwards [hCover] with z hz
    exact propext ⟨fun hh => hh.1,fun hf => ⟨hf,hz⟩⟩
  have hWeakConst := weakGradientOn_congr_function hE.measurableSet hConst.symm
    (weak_gradient_const hE c)
  have hZero := weakGradientOn_unique hE (weakGradientOn_mono hEU hU) hWeakConst
  have hx := (ae_restrict_iff' hE.measurableSet).mp hZero.1
  have hy := (ae_restrict_iff' hE.measurableSet).mp hZero.2
  have hDzero : (∫⁻ z in OrbitSurface.fundamentalDomain Γ ∩ D, ρ z) = 0 := by
    refine (lintegral_congr_ae (g := fun _ => (0:ℝ≥0∞)) ?_).trans lintegral_zero
    filter_upwards [ae_restrict_of_ae (upperHalfPlane_ae_of_plane_ae (hx.and hy)),
      ae_restrict_mem ((OrbitSurface.measurable_fundamentalDomain Γ).inter hD)] with z hz hzD
    simp only [ρ,hz.1 hzD.2,hz.2 hzD.2,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,
      mul_zero,ENNReal.ofReal_zero,Pi.zero_apply]
  rwa [Measure.restrict_congr_set hInt,hDzero,zero_add,tsum_fintype] at hBudget

private theorem actual_opening_disjoint_old_area {I : Type*} [Fintype I]
    (S : I → Set ℍ) (hS : ∀ i, MeasurableSet (S i))
    (hInj : ∀ i, InjOn (OrbitSurface.projection Γ) (S i))
    (hDis : Pairwise fun i j => Disjoint (OrbitSurface.projection Γ '' S i)
      (OrbitSurface.projection Γ '' S j))
    (u : OrbitSurface Γ → ℂ) (hU : Continuous u) :
    (∑ i, OrbitSurface.area Γ ((OrbitSurface.projection Γ '' S i) ∩ {q | u q ≠ 0})) ≤
      OrbitSurface.area Γ {q | u q ≠ 0} := by
  let R (i : I) := (OrbitSurface.projection Γ '' S i) ∩ {q | u q ≠ 0}
  have hU' : MeasurableSet {q | u q ≠ 0} :=
    hU.measurable (isClosed_singleton (x := (0:ℂ))).isOpen_compl.measurableSet
  have hm (i : I) : MeasurableSet (R i) :=
    ((hS i).image_of_continuousOn_injOn
      (OrbitSurface.continuous_projection Γ).continuousOn (hInj i)).inter hU'
  have hd : Pairwise (Function.onFun Disjoint R) := by
    intro i j hij
    exact (hDis hij).mono inter_subset_left inter_subset_left
  calc
    _ = ∑' i : I, OrbitSurface.area Γ (R i) := (tsum_fintype _).symm
    _ = OrbitSurface.area Γ (⋃ i, R i) := (measure_iUnion hd hm).symm
    _ ≤ _ := measure_mono (iUnion_subset fun _ => inter_subset_right)

variable (Γ' : Subgroup SL(2,ℝ)) [DiscreteTopology Γ'] [IsCancelSMul Γ' ℍ]

/-- The core support charges its unchanged pieces at old support area
and the entire retained wedge at its physical area. No control is
requested of the cutoff outside the actual core. -/
theorem actual_opening_tile_support_area_le {I : Type*} [Fintype I]
    (S : I → Set ℍ) (hS : ∀ i, MeasurableSet (S i)) (A : I → SL(2,ℝ))
    (hInj : ∀ i, InjOn (OrbitSurface.projection Γ) (S i))
    (hInj' : ∀ i, InjOn (OrbitSurface.projection Γ') ((fun z : ℍ => A i • z) '' S i))
    (hDis : Pairwise fun i j => Disjoint (OrbitSurface.projection Γ '' S i)
      (OrbitSurface.projection Γ '' S j))
    (u : OrbitSurface Γ → ℂ) (v : OrbitSurface Γ' → ℂ) (hu : Continuous u)
    (hSame : ∀ i, ∀ z ∈ S i, v (OrbitSurface.projection Γ' (A i • z)) = u (OrbitSurface.projection Γ z))
    (W : Set ℍ) (hW : MeasurableSet W) (hWInj : InjOn (OrbitSurface.projection Γ') W)
    (K : Set (OrbitSurface Γ'))
    (hCover : ∀ᵐ q ∂ OrbitSurface.area Γ', q ∈ K →
      q ∈ OrbitSurface.projection Γ' '' W ∨
        q ∈ ⋃ i, OrbitSurface.projection Γ' '' ((fun z : ℍ => A i • z) '' S i)) :
    OrbitSurface.area Γ' (K ∩ {q | v q ≠ 0}) ≤
      OrbitSurface.area Γ {q | u q ≠ 0} + volume W := by
  let T (i : I) := OrbitSurface.projection Γ' '' ((fun z : ℍ => A i • z) '' S i) ∩ {q | v q ≠ 0}
  let B := OrbitSurface.projection Γ' '' W
  have hSub : ∀ᵐ q ∂ OrbitSurface.area Γ', q ∈ K ∩ {q | v q ≠ 0} → q ∈ (⋃ i, T i) ∪ B := by
    filter_upwards [hCover] with q hq hqK
    rcases hq hqK.1 with h | h
    · exact Or.inr h
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact Or.inl (mem_iUnion.mpr ⟨i,hi,hqK.2⟩)
  have hSum : OrbitSurface.area Γ' (⋃ i, T i) ≤ ∑ i, OrbitSurface.area Γ' (T i) := by
    simpa only [tsum_fintype] using (measure_iUnion_le (μ := OrbitSurface.area Γ') T)
  have hEach (i : I) := actual_opening_unchanged_tile_support_area Γ Γ' u v hu
    (A i) (S i) (hS i) (hInj i) (hInj' i) (hSame i)
  calc
    _ ≤ OrbitSurface.area Γ' ((⋃ i, T i) ∪ B) := measure_mono_ae hSub
    _ ≤ OrbitSurface.area Γ' (⋃ i, T i) + OrbitSurface.area Γ' B := measure_union_le _ _
    _ ≤ (∑ i, OrbitSurface.area Γ' (T i)) + volume W := by
      rw [OrbitSurface.area_image Γ' hW hWInj]
      exact add_le_add hSum le_rfl
    _ = (∑ i, OrbitSurface.area Γ ((OrbitSurface.projection Γ '' S i) ∩ {q | u q ≠ 0})) +
        volume W := congrArg (· + volume W) (Finset.sum_congr rfl fun i _ => hEach i)
    _ ≤ _ := add_le_add (actual_opening_disjoint_old_area Γ S hS hInj hDis u hu) le_rfl

/-- The globally pasted cutoff charges old Dirichlet energy once, plus
its literal single wedge energy. The open exterior is constant. -/
theorem actual_opening_tile_gradientEnergy_le_of_tile_comparison {I : Type*} [Fintype I]
    (S : I → Set ℍ) (hS : ∀ i, MeasurableSet (S i)) (A : I → SL(2,ℝ))
    (hInj : ∀ i, InjOn (OrbitSurface.projection Γ) (S i))
    (hInj' : ∀ i, InjOn (OrbitSurface.projection Γ') ((fun z : ℍ => A i • z) '' S i))
    (hDis : Pairwise fun i j => Disjoint (OrbitSurface.projection Γ '' S i)
      (OrbitSurface.projection Γ '' S j))
    (u : OrbitSurface Γ → ℂ) (v : OrbitSurface Γ' → ℂ)
    (gx gy Gx Gy : Plane → ℂ)
    (hu : IsWeakGradient Γ u gx gy) (hv : IsWeakGradient Γ' v Gx Gy)
    (hInv : ∀ γ : Γ, ∀ᵐ z : ℍ ∂volume, weakPieceDensity gx gy (γ • z) = weakPieceDensity gx gy z)
    (hInv' : ∀ γ : Γ', ∀ᵐ z : ℍ ∂volume, weakPieceDensity Gx Gy (γ • z) = weakPieceDensity Gx Gy z)
    (hLocal : ∀ i, actualWeakPieceEnergy ((fun z : ℍ => A i • z) '' S i) Gx Gy =
      actualWeakPieceEnergy (S i) gx gy)
    (W : Set ℍ) (hW : MeasurableSet W) (hWInj : InjOn (OrbitSurface.projection Γ') W)
    (E : Set Plane) (hE : IsOpen E) (hEU : E ⊆ upperPlane) (c : ℂ)
    (hConst : EqOn (planeLift Γ' v) (fun _ => c) E)
    (hCover : ∀ᵐ z : ℍ ∂volume, (z.re,z.im) ∈ E ∨
      OrbitSurface.projection Γ' z ∈ OrbitSurface.projection Γ' '' W ∨
      OrbitSurface.projection Γ' z ∈
        ⋃ i, OrbitSurface.projection Γ' '' ((fun x : ℍ => A i • x) '' S i)) :
    gradientEnergy Γ' Gx Gy ≤ gradientEnergy Γ gx gy + actualWeakPieceEnergy W Gx Gy := by
  let T : Option I → Set ℍ := fun i => i.elim W (fun j => (fun z : ℍ => A j • z) '' S j)
  have hT : ∀ i, MeasurableSet (T i) := by
    intro i
    cases i with
    | none => exact hW
    | some j => exact (Homeomorph.smul (A j)).measurableEmbedding.measurableSet_image.mpr (hS j)
  have hTI : ∀ i, InjOn (OrbitSurface.projection Γ') (T i) := by
    intro i
    cases i with
    | none => exact hWInj
    | some j => exact hInj' j
  have hCov : ∀ᵐ z : ℍ ∂volume, (z.re,z.im) ∈ E ∨
      z ∈ ⋃ i, OrbitSurface.projection Γ' ⁻¹' (OrbitSurface.projection Γ' '' T i) := by
    filter_upwards [hCover] with z hz
    rcases hz with hz | hz | hz
    · exact Or.inl hz
    · exact Or.inr (mem_iUnion.mpr ⟨none,hz⟩)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact Or.inr (mem_iUnion.mpr ⟨some i,hi⟩)
  have hTotal := actual_opening_energy_covered_by_tiles Γ' T hT hTI v Gx Gy hv hInv'
    E hE hEU c hConst hCov
  calc
    _ ≤ ∑ i, actualWeakPieceEnergy (T i) Gx Gy := hTotal
    _ = (∑ i, actualWeakPieceEnergy (S i) gx gy) + actualWeakPieceEnergy W Gx Gy := by
      rw [Fintype.sum_option]
      change actualWeakPieceEnergy W Gx Gy +
        (∑ i, actualWeakPieceEnergy ((fun z : ℍ => A i • z) '' S i) Gx Gy) = _
      simp only [hLocal,add_comm]
    _ ≤ _ := add_le_add (actual_opening_disjoint_old_energy Γ S hS hInj hDis u gx gy hu hInv) le_rfl

theorem actual_opening_tile_gradientEnergy_le {I : Type*} [Fintype I]
    (S : I → Set ℍ) (hS : ∀ i, MeasurableSet (S i)) (A : I → SL(2,ℝ))
    (hInj : ∀ i, InjOn (OrbitSurface.projection Γ) (S i))
    (hInj' : ∀ i, InjOn (OrbitSurface.projection Γ') ((fun z : ℍ => A i • z) '' S i))
    (hDis : Pairwise fun i j => Disjoint (OrbitSurface.projection Γ '' S i)
      (OrbitSurface.projection Γ '' S j))
    (u : OrbitSurface Γ → ℂ) (v : OrbitSurface Γ' → ℂ)
    (gx gy Gx Gy : Plane → ℂ)
    (hu : IsWeakGradient Γ u gx gy) (hv : IsWeakGradient Γ' v Gx Gy)
    (O : I → Set Plane) (hO : ∀ i, IsOpen (O i)) (hUp : ∀ i, O i ⊆ upperPlane)
    (hSO : ∀ i, ∀ z ∈ S i, (z.re,z.im) ∈ O i)
    (hSame : ∀ i, EqOn (planeLift Γ u ∘ moebiusPlane (A i)⁻¹)
      (planeLift Γ' v) (framedOpenSet (A i) (O i)))
    (W : Set ℍ) (hW : MeasurableSet W) (hWInj : InjOn (OrbitSurface.projection Γ') W)
    (E : Set Plane) (hE : IsOpen E) (hEU : E ⊆ upperPlane) (c : ℂ)
    (hConst : EqOn (planeLift Γ' v) (fun _ => c) E)
    (hCover : ∀ᵐ z : ℍ ∂volume, (z.re,z.im) ∈ E ∨
      OrbitSurface.projection Γ' z ∈ OrbitSurface.projection Γ' '' W ∨
      OrbitSurface.projection Γ' z ∈
        ⋃ i, OrbitSurface.projection Γ' '' ((fun x : ℍ => A i • x) '' S i)) :
    gradientEnergy Γ' Gx Gy ≤ gradientEnergy Γ gx gy + actualWeakPieceEnergy W Gx Gy := by
  apply actual_opening_tile_gradientEnergy_le_of_tile_comparison Γ Γ' S hS A hInj hInj' hDis
    u v gx gy Gx Gy hu hv (actual_whole_weak_density_deck_invariant Γ u gx gy hu)
    (actual_whole_weak_density_deck_invariant Γ' v Gx Gy hv) ?_ W hW hWInj E hE hEU c hConst hCover
  intro i
  exact actual_opening_unchanged_tile_energy Γ Γ' u v gx gy Gx Gy hu hv (A i) (hO i)
    (hUp i) (S i) (hS i) (hSO i) (hSame i)

end WP.V5.CuspOpening
