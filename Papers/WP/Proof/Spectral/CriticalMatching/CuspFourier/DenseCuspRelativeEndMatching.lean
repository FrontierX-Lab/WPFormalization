import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspRelativeDeepTail
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspRelativeEndGenerator
import Papers.WP.Proof.External.RelativeCompactSubsurfaceComplement
import Papers.WP.Proof.Geometry.ActualRelativeExterior.Closure

/-! Recognize the exact old frontier circle carrying a given genuine
parabolic monodromy of the convex core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.V5.Stage1.SupportRelativeCandidate WP.V5.Stage1.RelativeIncidence
open WP.V5.Stage1.SubsurfaceCandidate
open WP.Topology.SimpleLoopPrimitive

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "Q" => OrbitSurface Γ
local notation "π" => OrbitSurface.projection Γ

/-- A true parabolic deck return in the given normal convex core is carried
by an entire old frontier circle, with its exact original parameter. A
cylinder's angular coordinate is adjusted to this indexed circle. -/
theorem actual_relative_core_cusp_matches_old_frontier
    (C : Set ℍ) (hInv : Invariant Γ C) (hC : IsClosed C) (hConv : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (hGeo : LocallyGeodesicBoundary C)
    (hFG : Γ.FG) (hNon : ¬ IsCyclic Γ)
    (hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (hFront : IsCompact (frontier (imageDomain Γ C)))
    (r : ℕ) (eQ : (Fin r × LoopCircle) ≃ₜ physicalBoundary Γ C)
    (K : Set (Space Γ C)) (hK : IsCompact K) (hReg : closure (interior K) = K)
    (hInt : K ⊆ surfaceInterior Γ C) [PathConnectedSpace K]
    (k : ℕ) (eK : (Fin k × LoopCircle) ≃ₜ frontier K) (p : K)
    (hPi : Function.Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(K, Space Γ C)) p))
    (b : Γ) (hb : b ≠ 1) (hPar : |Matrix.trace (b : SL(2, ℝ)).val| = 2) :
    ∃ i : Fin k,
      let f := mapLoop (⟨Subtype.val, continuous_subtype_val⟩ : C(Space Γ C, Q)) (boundaryCircleLoop eK i)
      ∃ (F : C(unitInterval, ℍ)) (a : Γ) (n : ℤ),
        (π ∘ F = f.map) ∧ F 1 = (a : SL(2, ℝ)) • F 0 ∧ a ^ n = b := by
  classical
  let j : Space Γ C → Q := Subtype.val
  let K₀ := j '' K
  have hK₀ : IsCompact K₀ := hK.image continuous_subtype_val
  obtain ⟨a₀, δ, _, _, hConn, hNC, hUC, hUK, z, hz, hzRet⟩ :=
    actual_closed_cusp_tail_beyond_compact_in_core Γ C hInv hC hConv o ho hFront K₀ hK₀ b hb hPar
  let U₀ := closure (WP.Geometry.HyperbolicCusps.cuspRegion Γ δ a₀.val)
  let T := j ⁻¹' U₀
  let q : Space Γ C := ⟨π z, hUC hz⟩
  have hq : q ∈ Kᶜ := fun h => Set.disjoint_left.mp hUK hz ⟨q, h, rfl⟩
  let V := connectedComponentIn Kᶜ q
  let w (x : U₀) : Space Γ C := ⟨x.val, hUC x.property⟩
  have hT : range w = T := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩
  let : ConnectedSpace U₀ := isConnected_iff_connectedSpace.mp hConn
  have hw : Continuous w := Continuous.subtype_mk continuous_subtype_val _
  have hConnectedT : IsConnected T := hT ▸ isConnected_range hw
  have hTclosed : IsClosed T := isClosed_closure.preimage continuous_subtype_val
  have hTnoncompact : ¬ IsCompact T := by
    intro h
    apply hNC
    have hImg : j '' T = U₀ := by
      apply Subset.antisymm
      · exact image_preimage_subset _ _
      · intro x hx
        exact ⟨⟨x, hUC hx⟩, hx, rfl⟩
    change IsCompact U₀
    exact hImg ▸ h.image continuous_subtype_val
  have hqT : q ∈ T := hz
  have hTsub : T ⊆ V := hConnectedT.isPreconnected.subset_connectedComponentIn hqT
    (fun x hx hxK => Set.disjoint_left.mp hUK hx ⟨x, hxK, rfl⟩)
  have hVnoncompact : ¬ IsCompact (closure V) := fun h =>
    hTnoncompact (h.of_isClosed_subset hTclosed (hTsub.trans subset_closure))
  have hCases := SupportRelativeClassical.compact_subsurface_relative_exterior.2
    Γ hFG hNon C hInv hC hConv ⟨o, ho⟩ hGeo hArea hFront r eQ
    K hK hReg hInt k eK p hPi q hq
  obtain ⟨i, hi⟩ := hCases
  have hCusp : RelativeCusp V (indexedCircle eK i) := by
    rcases hi with h | ⟨v, h⟩ | h
    · obtain ⟨e, _, _⟩ := h
      let : CompactSpace ClosedDisk := by unfold ClosedDisk; infer_instance
      exact False.elim (hVnoncompact ((closure_range V e) ▸
        isCompact_range (continuous_subtype_val.comp e.continuous)))
    · obtain ⟨e, _, _, _⟩ := h
      exact False.elim (hVnoncompact ((closure_range V e) ▸
        isCompact_range (continuous_subtype_val.comp e.continuous)))
    · exact h
  obtain ⟨e, _, hZero⟩ := hCusp
  let T₀ := Ici (0 : ℝ)
  let t₀ : T₀ := ⟨0, by change (0 : ℝ) ≤ 0; exact le_rfl⟩
  let f₀ (t : LoopCircle) : Space Γ C := (e (t, t₀)).val
  let fK (t : LoopCircle) : Space Γ C := (eK (i, t)).val
  have hf₀ : IsEmbedding f₀ :=
    (continuous_subtype_val.comp (e.continuous.comp (continuous_id.prodMk continuous_const))).isClosedEmbedding
      (fun u v h => congrArg Prod.fst (e.injective (Subtype.ext h))) |>.isEmbedding
  have hfK : IsEmbedding fK :=
    (continuous_subtype_val.comp (eK.continuous.comp (continuous_const.prodMk continuous_id))).isClosedEmbedding
      (fun u v h => congrArg Prod.snd (eK.injective (Subtype.ext h))) |>.isEmbedding
  let e₀ := hf₀.toHomeomorph.trans (Homeomorph.setCongr (show range f₀ = range fK from hZero))
  let eK' := hfK.toHomeomorph
  let θ : LoopCircle ≃ₜ LoopCircle := eK'.trans e₀.symm
  have hAlign (t : LoopCircle) : f₀ (θ t) = fK t :=
    congrArg Subtype.val (e₀.apply_symm_apply (eK' t))
  let U := j '' closure V
  let eU : (LoopCircle × T₀) ≃ₜ U :=
    ((Homeomorph.prodCongr θ (Homeomorph.refl T₀)).trans e).trans
      (IsEmbedding.subtypeVal.homeomorphImage (closure V))
  have hUU : U₀ ⊆ U := by
    intro x hx
    let y : Space Γ C := ⟨x, hUC hx⟩
    have hy : y ∈ T := hx
    exact ⟨y, subset_closure (hTsub hy), rfl⟩
  have hRet : b • z ∈ connectedComponentIn (π ⁻¹' U) z :=
    connectedComponentIn_mono z (preimage_mono hUU) hzRet
  obtain ⟨F, a, n, hF, hEnd, hPow⟩ :=
    actual_closed_end_power_of_attaching_loop Γ U eU z (hUU hz) b hRet
  refine ⟨i, F, a, n, ?_, hEnd, hPow⟩
  funext t
  have h := congrFun hF t
  change π (F t) = (f₀ (θ (Quot.mk loopCircleEndpoint t))).val at h
  rw [hAlign] at h
  exact h

end WP.V5.Stage1.DenseCuspZero
