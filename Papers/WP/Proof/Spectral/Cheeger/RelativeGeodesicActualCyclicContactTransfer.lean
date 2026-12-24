import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicMeridianCyclicSupport
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRailCrossingElimination
import Mathlib.Topology.SeparatedMap

/-! A local motion of the original cut stays in an embedded cyclic
sheet and its bounded deletion removes two literal cyclic contacts. -/

noncomputable section
set_option autoImplicit false
open Filter Function Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain WP.External.ShortLoopStraighteningGeometry
open WP.Topology.ActualEssentialAnnulus

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

local notation "π" => OrbitSurface.projection Γ

/-- The original lifted motion of an initial point in the cyclic sheet
stays in that same sheet throughout its actual supported trajectory. -/
theorem actual_cyclic_sheet_contains_supported_original_lift_motion
    (γ : Γ) (M : CompactCutIsotopy Γ C) (U : Set (OrbitSurface Γ))
    (hFix : ∀ (t : unitInterval) z, π z ∉ U → M.coverLift (t,z) = z) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → U ⊆ p '' V →
      ∀ z : ℍ, πK z ∈ V → ∀ t : unitInterval, πK (M.coverLift (t,z)) ∈ V := by
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let hK : K ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let πK := OrbitSurface.projection K
  let p := SubgroupLoops.inclusion K Γ hK
  change ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → U ⊆ p '' V → _
  intro V hV hInj hSub z hz t
  let : DiscreteTopology K := SubgroupLoops.discrete_of_le K Γ hK
  let : IsCancelSMul K ℍ := SubgroupLoops.free_of_le K Γ hK
  have hP (x : ℍ) : p (πK x) = π x := SubgroupLoops.inclusion_projection K Γ hK x
  have hFix' (t : unitInterval) (y : OrbitSurface Γ) (hy : y ∉ U) : M.map t y = y := by
    obtain ⟨x,rfl⟩ := (OrbitSurface.projection_surjective Γ) y
    rw [← M.coverLift_projected, hFix t x hy]
  by_cases hzU : π z ∈ U
  · have hStay (u : unitInterval) : π (M.coverLift (u,z)) ∈ U := by
      rw [M.coverLift_projected]
      by_contra hBad
      have hFix'' := hFix' u (M.map u (π z)) hBad
      have hEq : (M.map u) (π z) = π z := (M.map u).injective hFix''
      exact hBad (hEq.symm ▸ hzU)
    let pV (x : V) := p x.val
    have hpV : Continuous pV := p.continuous.comp continuous_subtype_val
    have hOpen : IsOpenMap pV := (cyclic_projection_isOpenMap Γ γ).comp hV.isOpenMap_subtype_val
    have hInjV : Injective pV := fun x y h => Subtype.ext (hInj x.property y.property h)
    let e := (IsOpenEmbedding.of_continuous_injective_isOpenMap hpV hInjV hOpen).isEmbedding.toHomeomorph
    have hRange : range pV = p '' V := by
      ext x
      exact ⟨by rintro ⟨y,rfl⟩; exact ⟨y.val,y.property,rfl⟩,
        by rintro ⟨y,hy,he⟩; exact ⟨⟨y,hy⟩,he⟩⟩
    let L (u : unitInterval) := M.coverLift (u,z)
    have hL : Continuous L := M.coverLift.continuous.comp (continuous_id.prodMk continuous_const)
    let F (u : unitInterval) := (e.symm ⟨π (L u),hRange.symm ▸ hSub (hStay u)⟩).val
    have hF : Continuous F := continuous_subtype_val.comp (e.symm.continuous.comp
      (((OrbitSurface.continuous_projection Γ).comp hL).subtype_mk _))
    have hProjF (u : unitInterval) : p (F u) = π (L u) := congrArg Subtype.val (e.apply_symm_apply _)
    have hZero : F 0 = πK (L 0) := by
      apply hInj (e.symm ⟨π (L 0),hRange.symm ▸ hSub (hStay 0)⟩).property
      · change πK (M.coverLift (0,z)) ∈ V
        simpa only [M.coverLift_zero] using hz
      · exact (hProjF 0).trans (hP _).symm
    have hEq : F = πK ∘ L := (T2Space.isSeparatedMap p).eq_of_comp_eq
      (cyclic_projection_local_homeomorph Γ γ).isLocallyInjective hF
      ((OrbitSurface.continuous_projection K).comp hL)
      (funext fun u => (hProjF u).trans (hP _).symm) 0 hZero
    change πK (L t) ∈ V
    rw [← (show F t = πK (L t) from congrFun hEq t)]
    exact (e.symm ⟨π (L t), hRange.symm ▸ hSub (hStay t)⟩).property
  · rw [hFix t z hzU]
    exact hz

/-- The actual cyclic contacts remaining after a bounded deletion are precisely
the original period contacts outside the deleted test. -/
theorem actual_bounded_meridian_deletion_exact_original_cyclic_contacts
    (γ : Γ) (M : CompactCutIsotopy Γ C) (q : ℝ → ℍ) (U T : Set (OrbitSurface Γ)) (hTU : T ⊆ U)
    (hFix : ∀ (t : unitInterval) z, π z ∉ U → M.coverLift (t,z) = z) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    let v (t : ℝ) := M.coverLift (1,q t)
    ∀ (V S : Set (OrbitSurface K)), IsOpen V → InjOn p V → U ⊆ p '' V →
    (∀ t, πK (q t) ∈ V) →
    (∀ z ∈ V, p z ∈ U → (z ∈ S ↔ p z ∈ T)) →
    (Ico (0 : ℝ) 1 ∩ (π ∘ q) ⁻¹' T).ncard = 2 →
    Disjoint (Ico (0 : ℝ) 1) ((π ∘ v) ⁻¹' T) →
    (Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' S).Finite →
    (∀ t, πK (v t) ∈ V) ∧ (Ico (0 : ℝ) 1 ∩ (πK ∘ v) ⁻¹' S).Finite ∧
    (Ico (0 : ℝ) 1 ∩ (πK ∘ v) ⁻¹' S) =
      (Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' S) \ (Ico (0 : ℝ) 1 ∩ (π ∘ q) ⁻¹' T) ∧
    (Ico (0 : ℝ) 1 ∩ (πK ∘ v) ⁻¹' S).ncard + 2 = (Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' S).ncard := by
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let hK : K ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let πK := OrbitSurface.projection K
  let p := SubgroupLoops.inclusion K Γ hK
  let v (t : ℝ) := M.coverLift (1,q t)
  change ∀ (V S : Set (OrbitSurface K)), IsOpen V → InjOn p V → U ⊆ p '' V → _
  intro V S hV hInj hSub hOldV hLocal hCount hNew hFinite
  have hNewV (t : ℝ) : πK (v t) ∈ V := actual_cyclic_sheet_contains_supported_original_lift_motion γ M U
    hFix V hV hInj hSub (q t) (hOldV t) 1
  have hP (x : ℍ) : p (πK x) = π x := SubgroupLoops.inclusion_projection K Γ hK x
  have hStay (t : ℝ) (ht : π (q t) ∈ U) : π (v t) ∈ U := by
    rw [show π (v t) = M.map 1 (π (q t)) from M.coverLift_projected 1 (q t)]
    by_contra h
    obtain ⟨x,hx⟩ := OrbitSurface.projection_surjective Γ (M.map 1 (π (q t)))
    have hOut : π x ∉ U := hx.symm ▸ h
    have he := congrArg π (hFix 1 x hOut)
    rw [M.coverLift_projected,hx] at he
    have hEq : M.map 1 (π (q t)) = π (q t) := (M.map 1).injective he
    exact h (hEq.symm ▸ ht)
  let E := Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' S
  let N := Ico (0 : ℝ) 1 ∩ (πK ∘ v) ⁻¹' S
  let B := Ico (0 : ℝ) 1 ∩ (π ∘ q) ⁻¹' T
  have hB : B ⊆ E := by
    rintro t ⟨ht,hT⟩
    have hU : π (q t) ∈ U := hTU hT
    exact ⟨ht,(hLocal _ (hOldV t) ((hP _).symm ▸ hU)).mpr ((hP _).symm ▸ hT)⟩
  have hDiff : N = E \ B := by
    ext t
    constructor
    · rintro ⟨ht,hs⟩
      have hOut : π (q t) ∉ U := by
        intro hIn
        have hProjected : p (πK (v t)) ∈ U := (hP _).symm ▸ hStay t hIn
        have htT := (hLocal _ (hNewV t) hProjected).mp hs
        have htT' : π (v t) ∈ T := hP (v t) ▸ htT
        exact disjoint_left.mp hNew ht htT'
      have he : v t = q t := hFix 1 (q t) hOut
      have hOld : πK (q t) ∈ S := by
        rw [←he]
        exact hs
      exact ⟨⟨ht,hOld⟩,fun hb => hOut (hTU hb.2)⟩
    · rintro ⟨⟨ht,hs⟩,hB'⟩
      have hOut : π (q t) ∉ U := by
        intro hU
        have htT := (hLocal _ (hOldV t) ((hP _).symm ▸ hU)).mp hs
        have htT' : π (q t) ∈ T := hP (q t) ▸ htT
        exact hB' ⟨ht,htT'⟩
      have he : v t = q t := hFix 1 (q t) hOut
      have hNS : πK (v t) ∈ S := by rw [he]; exact hs
      exact ⟨ht,hNS⟩
  have hFinN : N.Finite := by rw [hDiff]; exact hFinite.subset sdiff_subset
  refine ⟨hNewV,hFinN,hDiff,?_⟩
  change N.ncard + 2 = E.ncard
  rw [hDiff,← hCount]
  exact ncard_sdiff_add_ncard_of_subset hB hFinite

/-- An actual supported bounded-meridian deletion drops exactly two cyclic
contacts on the original unit period. -/
theorem actual_bounded_meridian_deletion_reduces_original_cyclic_contacts
    (γ : Γ) (M : CompactCutIsotopy Γ C) (q : ℝ → ℍ) (U T : Set (OrbitSurface Γ)) (hTU : T ⊆ U)
    (hFix : ∀ (t : unitInterval) z, π z ∉ U → M.coverLift (t,z) = z) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    let v (t : ℝ) := M.coverLift (1,q t)
    ∀ (V S : Set (OrbitSurface K)), IsOpen V → InjOn p V → U ⊆ p '' V →
    (∀ t, πK (q t) ∈ V) →
    (∀ z ∈ V, p z ∈ U → (z ∈ S ↔ p z ∈ T)) →
    (Ico (0 : ℝ) 1 ∩ (π ∘ q) ⁻¹' T).ncard = 2 →
    Disjoint (Ico (0 : ℝ) 1) ((π ∘ v) ⁻¹' T) →
    (Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' S).Finite →
    (∀ t, πK (v t) ∈ V) ∧ (Ico (0 : ℝ) 1 ∩ (πK ∘ v) ⁻¹' S).Finite ∧
    (Ico (0 : ℝ) 1 ∩ (πK ∘ v) ⁻¹' S).ncard + 2 = (Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' S).ncard := by
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
  change ∀ (V S : Set (OrbitSurface K)), IsOpen V → InjOn p V → U ⊆ p '' V → _
  intro V S hV hInj hSub hOldV hLocal hCount hNew hFinite
  obtain ⟨hNewV,hFin,_,hDrop⟩ := actual_bounded_meridian_deletion_exact_original_cyclic_contacts
    γ M q U T hTU hFix V S hV hInj hSub hOldV hLocal hCount hNew hFinite
  exact ⟨hNewV,hFin,hDrop⟩

/-- Shrink the actual physical support around a clean cap so its cyclic
meridian contacts coincide with the selected bounded meridian. The
clip and cyclic sheet are both retained on their original covers. -/
theorem exists_actual_meridian_support_restricted_to_cyclic_clip
    (γ : Γ) (Ω A : Set ℍ) (hΩ : IsOpen Ω) (hA : A ⊆ Ω)
    (rail : ℝ → ℍ) {l u v r : ℝ} (hlu : l < u) (hvr : v < r)
    (hRail : MapsTo rail (Icc l r) Ω) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    ∀ (V : Set (OrbitSurface K)) (ray : ℝ → OrbitSurface K),
      InjOn p V → πK '' Ω ⊆ V → IsClosedEmbedding ray →
      (∀ t, πK (rail t) = ray t) →
      (∀ x ∈ A, ∀ t, πK x = ray t → t ∈ Icc u v) →
      ∃ W : Set ℍ, IsOpen W ∧ A ⊆ W ∧ W ⊆ Ω ∧ π '' W ⊆ p '' V ∧
        ∀ y ∈ V, p y ∈ π '' W →
          (y ∈ range ray ↔ p y ∈ (π '' (rail '' Icc l r)) ∩ (π '' W)) := by
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let hK : K ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let πK := OrbitSurface.projection K
  let p := SubgroupLoops.inclusion K Γ hK
  change ∀ (V : Set (OrbitSurface K)) (ray : ℝ → OrbitSurface K), InjOn p V → _
  intro V ray hInj hV hClosed hLift hCap
  let R := ray '' (Iic l ∪ Ici r)
  let W := Ω ∩ πK ⁻¹' Rᶜ
  have hR : IsClosed R := hClosed.isClosedMap _ (isClosed_Iic.union isClosed_Ici)
  have hW : IsOpen W := hΩ.inter (hR.isOpen_compl.preimage (OrbitSurface.continuous_projection K))
  have hSub : W ⊆ Ω := inter_subset_left
  have hAW : A ⊆ W := by
    intro x hx
    refine ⟨hA hx,?_⟩
    rintro ⟨t,ht,he⟩
    have ht' := hCap x hx t he.symm
    rcases ht with h | h
    · exact hlu.not_ge (ht'.1.trans h)
    · exact hvr.not_ge (h.trans ht'.2)
  have hP (x : ℍ) : p (πK x) = π x := SubgroupLoops.inclusion_projection K Γ hK x
  have hWV : π '' W ⊆ p '' V := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨πK x,hV (mem_image_of_mem πK (hSub hx)),hP x⟩
  refine ⟨W,hW,hAW,hSub,hWV,?_⟩
  intro y hy hyW
  constructor
  · rintro ⟨t,he⟩
    obtain ⟨x,hx,hxProj⟩ := hyW
    have hX : πK x = y := hInj (hV (mem_image_of_mem πK (hSub hx))) hy ((hP x).trans hxProj)
    have hT : t ∉ Iic l ∪ Ici r := fun h => hx.2 ⟨t,h,he.trans hX.symm⟩
    have ht : t ∈ Icc l r := ⟨(not_le.mp (fun h => hT (Or.inl h))).le,
      (not_le.mp (fun h => hT (Or.inr h))).le⟩
    have hLift' : πK (rail t) = ray t := hLift t
    have hFinish : π (rail t) = p y :=
      (hP _).symm.trans (congrArg p (hLift'.trans he))
    exact ⟨⟨rail t,⟨t,ht,rfl⟩,hFinish⟩,⟨x,hx,hxProj⟩⟩
  · rintro ⟨⟨x,⟨t,ht,rfl⟩,he⟩,_⟩
    have htV : πK (rail t) ∈ V := hV (mem_image_of_mem πK (hRail ht))
    have hEq : πK (rail t) = y := hInj htV hy ((hP _).trans he)
    exact ⟨t,(hLift t).symm.trans hEq⟩


end WP.Spectral.RelativeGeodesic
