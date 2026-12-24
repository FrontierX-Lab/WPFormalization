import Papers.WP.Proof.Geometry.ActualFiniteCutCuspClasses
import Papers.WP.Proof.Geometry.ActualClosedCuspTails
import Papers.WP.Proof.Geometry.ActualParabolicRoot
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Catalogue

/-! A parabolic monodromy has a genuine closed cusp tail in its own
convex core, beyond any supplied compact subset of that same quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology Pointwise

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.CompactCoreBoundary

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "Q" => OrbitSurface Γ
local notation "π" => OrbitSurface.projection Γ

/-- A nontrivial actual parabolic return occurs within one genuine closed
connected end outside the compact part of the actual core. The tail is
noncompact in the complete quotient and stays within that core. -/
theorem actual_closed_cusp_tail_beyond_compact_in_core
    (C : Set ℍ) (hInv : Invariant Γ C) (hC : IsClosed C) (hConv : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (hFront : IsCompact (frontier (imageDomain Γ C)))
    (K : Set Q) (hK : IsCompact K)
    (b : Γ) (hb : b ≠ 1) (hPar : |Matrix.trace (b : SL(2, ℝ)).val| = 2) :
    ∃ (u : primitiveParabolics Γ) (δ : ℝ), 0 < δ ∧ δ < 1 / 4 ∧
      let U : Set Q := closure (cuspRegion Γ δ u.val)
      IsConnected U ∧ ¬ IsCompact U ∧ U ⊆ imageDomain Γ C ∧ Disjoint U K ∧
      ∃ z : ℍ, π z ∈ U ∧ b • z ∈ connectedComponentIn (π ⁻¹' U) z := by
  obtain ⟨a, k, _, hbPower, haTrace, haPrim, _⟩ := exists_actual_parabolic_root Γ b hb hPar
  have ha : a ≠ 1 := by
    intro h
    exact hb (by simpa [h] using hbPower)
  let u : primitiveParabolics Γ := ⟨a, ha, haTrace, haPrim⟩
  have hInvK : Invariant Γ (π ⁻¹' K) := by
    intro g z hz
    change π (g • z) ∈ K
    rw [OrbitSurface.projection_smul]
    exact hz
  have hImgK : imageDomain Γ (π ⁻¹' K) = K := image_preimage_eq _ (OrbitSurface.projection_surjective Γ)
  obtain ⟨rK, hrK, hGapK⟩ := exists_uniform_domain_displacement_gap Γ (π ⁻¹' K) o hInvK
    (hImgK.symm ▸ hK)
  have hImgC : imageDomain Γ (frontier C) = frontier (imageDomain Γ C) :=
    projected_frontier_eq Γ C hInv
  obtain ⟨rC, hrC, hGapC⟩ := exists_uniform_domain_displacement_gap Γ (frontier C) o
    (frontier_invariant Γ C hInv) (hImgC.symm ▸ hFront)
  let A := min (min rK rC) 1
  have hA : 0 < A := lt_min (lt_min hrK hrC) zero_lt_one
  have hAK : A ≤ rK := (min_le_left _ _).trans (min_le_left _ _)
  have hAC : A ≤ rC := (min_le_left _ _).trans (min_le_right _ _)
  have hA1 : A ≤ 1 := min_le_right _ _
  let δ := A / 8
  have hδ : 0 < δ := div_pos hA (by norm_num)
  have hquarter : δ < 1 / 4 := by dsimp [δ]; linarith
  have hSK : 2 * δ < rK := by dsimp [δ]; linarith
  have hSC : 2 * δ < rC := by dsimp [δ]; linarith
  let V := displacementRegion (a : SL(2, ℝ)) δ
  obtain ⟨z, hzC, hzV⟩ := exists_small_parabolic_displacement_in_convex Γ C hInv hConv
    o (interior_subset ho) a ha haTrace (2 * δ) (by positivity)
  obtain ⟨P, q, hForm⟩ := exists_signed_unipotent_frame (a : SL(2, ℝ)) haTrace
  have hq : q ≠ 0 := by
    intro h
    have he := cuspCoordinates_smul P (a : SL(2, ℝ)) q hForm o
    rw [h, add_zero] at he
    have hMove := (cuspCoordinates P).injective
      (show cuspCoordinates P ((a : SL(2, ℝ)) • o) = cuspCoordinates P o from by simpa using he)
    exact ha (IsCancelSMul.eq_one_of_smul (by exact hMove : a • o = o))
  have hPre : IsPreconnected V :=
    parabolic_displacement_preconnected P (a : SL(2, ℝ)) q δ hq hδ hForm
  have hCover : V ⊆ interior C ∪ Cᶜ := by
    rw [← hC.isOpen_compl.interior_eq, ← compl_frontier_eq_union_interior]
    intro x hxV hxF
    exact (hGapC x hxF a ha).not_gt ((show dist x ((a : SL(2, ℝ)) • x) < 2 * δ from hxV).trans hSC)
  have hVC : V ⊆ interior C :=
    (hPre.subset_or_subset isOpen_interior hC.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hCover).resolve_right (fun h => h hzV hzC)
  let U := closure (cuspRegion Γ δ a)
  have hUC : U ⊆ imageDomain Γ C :=
    closure_minimal (image_mono (hVC.trans interior_subset)) (imageDomain_closed Γ C hInv hC)
  have hUK : Disjoint U K := by
    change Disjoint (closure (π '' (displacementRegion (a : SL(2, ℝ)) δ))) K
    rw [closure_cuspRegion Γ a P q hForm hq δ hδ]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨w, hw, rfl⟩ hwp
    exact (hGapK w hwp a ha).not_gt ((show dist w ((a : SL(2, ℝ)) • w) ≤ 2 * δ from hw).trans_lt hSK)
  let R := cuspCutHeight q δ
  let e := actualClosedTailHomeomorph Γ a u.property P q hForm hq δ hδ hquarter
  let : ConnectedSpace (Ici R) := isConnected_iff_connectedSpace.mp isConnected_Ici
  have hConnU : IsConnected U := by
    change IsConnected (closure (cuspRegion Γ δ a))
    rw [← range_actualClosedTail Γ a P q hForm hq δ hδ]
    exact isConnected_range (actualClosedTail Γ a P q hForm δ).continuous
  have hNoncompactU : ¬ IsCompact U := by
    intro h
    let : CompactSpace U := isCompact_iff_compactSpace.mp h
    let f (p : U) : ℝ := (e.symm p).2.val
    have hf : Continuous f := continuous_subtype_val.comp (continuous_snd.comp e.symm.continuous)
    have hRange : range f = Ici R := by
      ext t
      constructor
      · rintro ⟨p, rfl⟩
        exact (e.symm p).2.property
      · intro ht
        exact ⟨e (0, ⟨t, ht⟩), by simp [f]⟩
    obtain ⟨v, hv⟩ := (hRange ▸ isCompact_range hf).bddAbove
    have ht : max R v + 1 ∈ Ici R := (le_max_left R v).trans (le_add_of_nonneg_right zero_le_one)
    have ht' : max R v + 1 ≤ v := hv ht
    linarith [le_max_right R v]
  have hAct (p : ℍ) (hp : p ∈ V) : a • p ∈ V := by
    change dist ((a : SL(2, ℝ)) • p) ((a : SL(2, ℝ)) • ((a : SL(2, ℝ)) • p)) < 2 * δ
    rw [(isometry_smul ℍ (a : SL(2, ℝ))).dist_eq]
    exact hp
  have hPow (n : ℕ) : (a ^ n) • z ∈ V := by
    induction n with
    | zero => rw [pow_zero, one_smul]; exact hzV
    | succ n h => rw [pow_succ', mul_smul]; exact hAct _ h
  have hVsub : V ⊆ π ⁻¹' U := fun w hw => subset_closure (mem_image_of_mem π hw)
  refine ⟨u, δ, hδ, hquarter, hConnU, hNoncompactU, hUC, hUK, z, hVsub hzV, ?_⟩
  rw [hbPower]
  exact (hPre.subset_connectedComponentIn hzV hVsub) (hPow k)

end WP.V5.Stage1.DenseCuspZero
