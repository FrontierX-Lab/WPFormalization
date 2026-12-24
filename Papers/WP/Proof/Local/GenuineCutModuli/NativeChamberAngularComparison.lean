import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberCollarRetwist
import Papers.WP.Proof.Local.GenuineCutModuli.BoundaryCircleLinearization

/-! A marked native chamber comparison can be made exactly signed affine
in each primitive physical angular coordinate, with the given original
interior germ unchanged. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 630000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open PhysicalCuspLabels
open WP.Topology.RelativeHomeomorphGerm

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (F : Finset (Classes.Primitive Γ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
  (z : ℍ) (hz : z ∈ cutOpen Γ F)

local notation "D" => pieceGroup Γ F z
local notation "C" => pieceDomain Γ F z
local notation "X" => Space D C
local notation "K" => ConnectedComponents (ConvexDomain.boundary D C)
local notation "ell" => physicalPeriod Γ F hs hd z hz
local notation "χ" => (fun k : K => fun t : AddCircle (ell k) =>
  (physicalCircle Γ F hs hd z hz k t).val.val)

/-- The angular circle of an actual physical cuff is a closed embedded circle
in its own original native closed chamber. -/
theorem native_physical_boundary_circle_isClosedEmbedding (k : K) :
    IsClosedEmbedding (χ k) := by
  let : Fact (0 < ell k) := ⟨physicalPeriod_pos Γ F hs hd z hz k⟩
  have hc : Continuous (χ k) :=
    (continuous_subtype_val.comp continuous_subtype_val).comp
      (physicalCircle Γ F hs hd z hz k).continuous
  exact hc.isClosedEmbedding (fun _ _ he =>
    (physicalCircle Γ F hs hd z hz k).injective (Subtype.ext (Subtype.ext he)))

/-- The actual boundary homeomorphisms of the given original closed
chamber become signed period rescalings under one supported correction.
The original chosen interior germ and the original named circles are retained. -/
theorem exists_native_chamber_angular_comparison_with_compact_support
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (f : X ≃ₜ Y) (L : K → ℝ) (hL : ∀ k, 0 < L k)
    (ψ : ∀ k, AddCircle (L k) → Y)
    (hψ : ∀ k, IsClosedEmbedding (ψ k))
    (hMatch : ∀ k, f '' range (χ k) = range (ψ k))
    (x₀ : ℍ) (hx₀ : x₀ ∈ cutComponent Γ F z) :
    ∃ (H : X ≃ₜ Y) (s : K → ℤ) (V W : Set X),
      (∀ k, s k = 1 ∨ s k = -1) ∧ IsOpen V ∧
      (⟨OrbitSurface.projection D x₀,⟨x₀,subset_closure hx₀,rfl⟩⟩ : X) ∈ V ∧
      EqOn H f V ∧ IsCompact W ∧ EqOn H f Wᶜ ∧
      ∀ (k : K) (t : AddCircle (ell k)), H (χ k t) =
        ψ k (AddCircle.homeomorphAddCircle (ell k) (L k)
          (physicalPeriod_pos Γ F hs hd z hz k).ne' (hL k).ne' (s k • t)) := by
  let : Finite K := finite_cut_boundary_components Γ F hs hd z hz
  obtain ⟨A,U,b,V,hA,hU,hSub,hRadial,hDis,hV,hVx,hVOut,hAxis⟩ :=
    exists_native_chamber_physical_collars Γ F hs hd z hz x₀ hx₀
  let c (k : K) : AddCircle (ell k) ≃ₜ range (χ k) :=
    (native_physical_boundary_circle_isClosedEmbedding Γ F hs hd z hz k).isEmbedding.toHomeomorph
  let d (k : K) : AddCircle (L k) ≃ₜ range (ψ k) := (hψ k).isEmbedding.toHomeomorph
  let g (k : K) := (c k).trans (((f.image (range (χ k))).trans
    (Homeomorph.setCongr (hMatch k))).trans (d k).symm)
  have hg (k : K) (t : AddCircle (ell k)) : ψ k (g k t) = f (χ k t) := by
    have he := congrArg Subtype.val ((d k).apply_symm_apply
      (((f.image (range (χ k))).trans (Homeomorph.setCongr (hMatch k))) (c k t)))
    exact he
  let e (k : K) := AddCircle.homeomorphAddCircle (ell k) (L k)
    (physicalPeriod_pos Γ F hs hd z hz k).ne' (hL k).ne'
  let v (k : K) : AddCircle (ell k) ≃ₜ AddCircle (ell k) := (g k).trans (e k).symm
  obtain ⟨s,G,hsS,hG,hChange⟩ := exists_relative_finite_cuff_linearization
    ell (physicalPeriod_pos Γ F hs hd z hz) A U hA hU hSub hDis b hRadial v
  have hCompact (k : K) : IsCompact (A k) := by
    let : Fact (0 < ell k) := ⟨physicalPeriod_pos Γ F hs hd z hz k⟩
    have hRange : range (fun p => (b k p).val) = A k := by
      ext x
      constructor
      · rintro ⟨p,rfl⟩
        exact (b k p).property
      · intro hx
        obtain ⟨p,hp⟩ := (b k).surjective ⟨x,hx⟩
        exact ⟨p,congrArg Subtype.val hp⟩
    rw [← hRange]
    exact isCompact_range (continuous_subtype_val.comp (b k).continuous)
  have hFix : EqOn (G.trans f) f (⋃ k, A k)ᶜ := fun x hx => congrArg f (hG hx)
  refine ⟨G.trans f,s,V,⋃ k, A k,hsS,hV,hVx,hFix.mono hVOut,isCompact_iUnion hCompact,hFix,fun k t => ?_⟩
  · have hEq := hChange k t
    rw [hAxis k,hAxis k] at hEq
    change f (G (χ k t)) = _
    rw [hEq,← hg k]
    change ψ k (g k ((g k).symm (e k (s k • t)))) = _
    rw [(g k).apply_symm_apply]


/-- The actual boundary homeomorphisms of the given original closed
chamber become signed period rescalings under one supported correction.
The original chosen interior germ and the original named circles are retained. -/
theorem exists_native_chamber_angular_comparison
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (f : X ≃ₜ Y) (L : K → ℝ) (hL : ∀ k, 0 < L k)
    (ψ : ∀ k, AddCircle (L k) → Y)
    (hψ : ∀ k, IsClosedEmbedding (ψ k))
    (hMatch : ∀ k, f '' range (χ k) = range (ψ k))
    (x₀ : ℍ) (hx₀ : x₀ ∈ cutComponent Γ F z) :
    ∃ (H : X ≃ₜ Y) (s : K → ℤ) (V : Set X),
      (∀ k, s k = 1 ∨ s k = -1) ∧ IsOpen V ∧
      (⟨OrbitSurface.projection D x₀,⟨x₀,subset_closure hx₀,rfl⟩⟩ : X) ∈ V ∧
      EqOn H f V ∧
      ∀ (k : K) (t : AddCircle (ell k)), H (χ k t) =
        ψ k (AddCircle.homeomorphAddCircle (ell k) (L k)
          (physicalPeriod_pos Γ F hs hd z hz k).ne' (hL k).ne' (s k • t)) := by
  obtain ⟨H,s,V,_,hs,hV,hVx,hAgree,_,_,hAngle⟩ :=
    exists_native_chamber_angular_comparison_with_compact_support Γ F hs hd z hz
      f L hL ψ hψ hMatch x₀ hx₀
  exact ⟨H,s,V,hs,hV,hVx,hAgree,hAngle⟩

end WP.V5.Local.MarkedReference
