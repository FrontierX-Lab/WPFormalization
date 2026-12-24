import Papers.WP.Proof.Local.GenuineCutModuli.NativeCompletedReferenceOrientations
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMobiusProjectionGerm
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedEndDiskGerm

/-! An exact prescribed labelled comparison of the native completed
chamber has an oriented original lift with a true common Möbius germ. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set Metric Filter Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.Topology PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.Representation WP.V5.Local.FN
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open RelativeHomeomorphGerm PlanarDiskCollarGerm

private theorem closedCylinderEnd_disjoint_interior {X ι : Type*} [TopologicalSpace X]
    {K : Set X} {L : ι → Type*} [∀ i, TopologicalSpace (L i)]
    (S : ClosedCylinderEnds K L) (i : ι) : Disjoint (interior K) (S.ends i) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  let j := S.chart i ⟨x,hy⟩
  have hj : j.1.val = 0 := (S.zero_iff i ⟨x,hy⟩).mp (interior_subset hx)
  let a (r : ℝ) : Ici (0 : ℝ) := ⟨max r 0,show 0 ≤ max r 0 from le_max_right _ _⟩
  let p (r : ℝ) := (S.chart i).symm (a r,j.2)
  have hp0 : (p 0).val = x := by
    have hJ : (a 0,j.2) = j := Prod.ext (Subtype.ext (by simpa [a] using hj.symm)) rfl
    change ((S.chart i).symm (a 0,j.2)).val = x
    rw [hJ,(S.chart i).symm_apply_apply]
  have hpC : Continuous (fun r => (p r).val) :=
    continuous_subtype_val.comp ((S.chart i).symm.continuous.comp
      (((continuous_id.max continuous_const).subtype_mk _).prodMk continuous_const))
  have hPoint : (p 0).val ∈ interior K := hp0.symm ▸ hx
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), (p r).val ∈ interior K :=
    hpC.continuousAt.eventually (isOpen_interior.mem_nhds hPoint)
  have hRight : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hpr⟩ := (hRight.and (he.filter_mono nhdsWithin_le_nhds)).exists
  have hh := (S.zero_iff i (p r)).mp (interior_subset hpr)
  change ((S.chart i) ((S.chart i).symm (a r,j.2))).1.val = 0 at hh
  rw [(S.chart i).apply_symm_apply] at hh
  change max r 0 = 0 at hh
  rw [max_eq_left hr.le] at hh
  exact hr.ne' hh

private theorem homeomorph_preserves_of_fixed_compl {X : Type*} [TopologicalSpace X]
    (G : X ≃ₜ X) (K : Set X) (hG : EqOn G id Kᶜ) : G '' K = K := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    by_contra h
    have he : G (G x) = G x := hG h
    exact h ((G.injective he).symm ▸ hx)
  · intro x hx
    obtain ⟨y,hy⟩ := G.surjective x
    exact ⟨y,by
      by_contra h
      have he : G y = y := hG h
      exact h ((he.symm.trans hy).symm ▸ hx),hy⟩

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hΓ : OrbitSurface.area Γ univ ≠ ⊤) (d : ℝ) (hd : 0 < d) (hdF : d < fillCut)
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd' : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "K₀" => deepParabolicTruncation Γ d
local notation "M₀" => coreBoundary Γ d
local notation "K" => finiteCutCompactCore Δ F z hz
local notation "M" => markedCoreBoundary Δ F hs hd' z hz hf
local notation "J" => markedIndex Δ F z
local notation "A" => actualTargetCompactSet Δ F z hz
local notation "T" => actualTargetClosedCylinderEnds Δ F hs hd' z hz
local notation "S" => actualClosedCuspCylinders Γ d hd (hdF.trans_le fillCut_small)
local notation "π" => OrbitSurface.projection Γ
local notation "ρ" => OrbitSurface.projection D

include hΓ

/-- The common labelled compact pair comparison matches all literal
complete ends with an oriented original cover lift and a genuine local
Möbius germ in the interior. -/
theorem exists_native_completed_oriented_reference_comparison_preserves_radius {g n : ℕ}
    (P : PairModel K₀ M₀ g n) (Q : PairModel K M g n)
    (hValid : 1 ≤ g ∨ 1 ≤ n) (β : ParabolicCuspClass Γ ≃ J) :
    ∃ (H : OrbitSurface Γ ≃ₜ OrbitSurface D) (G : ℍ ≃ₜ ℍ) (E : Γ ≃* D)
      (a : PSL2) (x : ℍ),
      H '' K₀ = A ∧ (∀ c, H '' (S).ends c = (T).ends (β c)) ∧ (S).MapsRadius T β H ∧
      IsotopicToIdentity G ∧ π x ∈ interior K₀ ∧
      π x = (referenceStockPoint Γ P hValid ⟨0,mem_ball_self zero_lt_one⟩).val ∧
      (∀ᶠ y in 𝓝 x, G y = a • y) ∧
      (∀ p, ρ (G p) = H (π p)) ∧
      ∀ (g : Γ) y, G (g • y) = E g • G y := by
  obtain ⟨p,H,hp,hpT,hpZero,hCore,hEnds,hRadius,hReflection⟩ :=
    exists_native_completed_reflected_reference_comparisons_preserve_radius Γ hΓ d hd hdF Δ F hs hd' z hz hf
      P Q hValid β
  have hp0 : 0 ∈ p.source := hp.symm ▸ mem_ball_self zero_lt_one
  have hpi : p 0 ∈ interior K₀ := hpT (p.map_source hp0)
  have hCenter : H false (p 0) ∈ interior A := by
    rw [← hCore false,← (H false).image_interior]
    exact mem_image_of_mem _ hpi
  obtain ⟨x,hx⟩ := OrbitSurface.projection_surjective Γ (p 0)
  obtain ⟨y,hy⟩ := OrbitSurface.projection_surjective D (H false (p 0))
  obtain ⟨a,ha⟩ := MulAction.exists_smul_eq PSL2 x y
  obtain ⟨L,hL,hNear⟩ := original_projection_chart_between_mobius_frames Γ D a x
  have hLp : p 0 ∈ L.source := hx ▸ hL
  have hL0 : L (p 0) = H false (p 0) := by
    rw [← hx,Filter.EventuallyEq.eq_of_nhds hNear,ha,hy,hx]
  let q := p.trans L
  have hq : 0 ∈ q.source := ⟨hp0,hLp⟩
  have hq0 : q 0 = H false (p 0) := hL0
  have hqU : q 0 ∈ interior A := hq0.symm ▸ hCenter
  obtain ⟨W,B,hW,hB,hNear'⟩ := exists_compact_correction_matching_reflected_candidates
    p q (H false) (H true) (seamTurn g n) (interior A) isOpen_interior hp0 hq hq0.symm hqU hReflection
  have hBase : ∃ i : Bool, B = (H i).trans W := by
    rcases hB with he | he
    · exact ⟨false,he⟩
    · exact ⟨true,he⟩
  obtain ⟨i,hi⟩ := hBase
  have hWA : W '' A = A :=
    homeomorph_preserves_of_fixed_compl W A (hW.mono (compl_subset_compl.mpr interior_subset))
  have hWE (c : J) : W '' (T).ends c = (T).ends c := by
    have ha : EqOn W id ((T).ends c) := fun q hq =>
      hW (fun h => Set.disjoint_left.mp (closedCylinderEnd_disjoint_interior T c) h hq)
    rw [ha.image_eq,image_id]
  have hM : ∀ᶠ y in 𝓝 x, ρ (a • y) = B (π y) := by
    have hP : Tendsto π (𝓝 x) (𝓝 (p 0)) :=
      hx ▸ (OrbitSurface.continuous_projection Γ).continuousAt
    have hInv : Tendsto p.symm (𝓝 (p 0)) (𝓝 0) := by
      have hP' := p.symm.continuousAt (p.map_source hp0)
      change Tendsto _ (𝓝 (p 0)) (𝓝 (p.symm (p 0))) at hP'
      rwa [p.left_inv hp0] at hP'
    have hNear'' : ∀ᶠ v in 𝓝 (p 0), B v = L v := by
      filter_upwards [hInv.eventually hNear',p.open_target.mem_nhds (p.map_source hp0)] with v hv hpv
      change B (p (p.symm v)) = L (p (p.symm v)) at hv
      rwa [p.right_inv hpv] at hv
    filter_upwards [hP.eventually hNear'',hNear] with y hy hy'
    exact hy'.symm.trans hy.symm
  obtain ⟨G,E,hG,hGerm,hProj,hDeck⟩ :=
    original_oriented_SL_quotient_lift_of_mobius_germ Γ D B a x hM
  refine ⟨B,G,E,a,x,?_,?_,?_,hG,hx.symm ▸ hpi,hx.trans hpZero,hGerm,hProj,hDeck⟩
  · rw [hi,show ((H i).trans W : OrbitSurface Γ → OrbitSurface D) = W ∘ (H i) from rfl,
      image_comp,hCore,hWA]
  · intro c
    rw [hi,show ((H i).trans W : OrbitSurface Γ → OrbitSurface D) = W ∘ (H i) from rfl,
      image_comp,hEnds,hWE]
  · intro c p
    obtain ⟨y,hy,hr⟩ := hRadius i c p
    have hWFix : W y.val = y.val := hW (fun h =>
      Set.disjoint_left.mp (closedCylinderEnd_disjoint_interior T (β c)) h y.property)
    refine ⟨y,?_,hr⟩
    rw [hi]
    change y.val = W (H i p.val)
    rw [← hy,hWFix]

/-- The original labelled, oriented completed reference comparison. -/
theorem exists_native_completed_oriented_reference_comparison {g n : ℕ}
    (P : PairModel K₀ M₀ g n) (Q : PairModel K M g n)
    (hValid : 1 ≤ g ∨ 1 ≤ n) (β : ParabolicCuspClass Γ ≃ J) :
    ∃ (H : OrbitSurface Γ ≃ₜ OrbitSurface D) (G : ℍ ≃ₜ ℍ) (E : Γ ≃* D)
      (a : PSL2) (x : ℍ),
      H '' K₀ = A ∧ (∀ c, H '' (S).ends c = (T).ends (β c)) ∧
      IsotopicToIdentity G ∧ π x ∈ interior K₀ ∧
      π x = (referenceStockPoint Γ P hValid ⟨0,mem_ball_self zero_lt_one⟩).val ∧
      (∀ᶠ y in 𝓝 x, G y = a • y) ∧
      (∀ p, ρ (G p) = H (π p)) ∧
      ∀ (g : Γ) y, G (g • y) = E g • G y := by
  obtain ⟨H,G,E,a,x,hCore,hEnds,_,hF,hInside,hChart,hGerm,hProj,hDeck⟩ :=
    exists_native_completed_oriented_reference_comparison_preserves_radius Γ hΓ d hd hdF
      Δ F hs hd' z hz hf P Q hValid β
  exact ⟨H,G,E,a,x,hCore,hEnds,hF,hInside,hChart,hGerm,hProj,hDeck⟩

end WP.V5.Local.MarkedReference
