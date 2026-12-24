import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberClosedLiftRetwist

/-! Adjust the real shifts on all named moving closed cuffs at once.
The exact marked deck action and an original interior germ are retained. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.BoundaryRelabelProposal

variable (Δ : Subgroup SL(2, ℝ))
  (F : Finset (Classes.Primitive Δ)) (z : ℍ)
  (Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (F' : Finset (Classes.Primitive Λ)) (z' : ℍ) (hz' : z' ∈ cutOpen Λ F')
  (hs' : ∀ c ∈ F', InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ c).axis)
    (Ico 0 (Classes.length Λ c)))
  (hd' : ∀ c ∈ F', ∀ e ∈ F', c ≠ e → Disjoint (Classes.trace Λ c) (Classes.trace Λ e))

local notation "C" => pieceDomain Δ F z
local notation "D" => pieceGroup Δ F z
local notation "C'" => pieceDomain Λ F' z'
local notation "D'" => pieceGroup Λ F' z'

include hz' hs' hd' in
/-- The affine shift on each specified target physical cuff can be set
independently for the exact original marked closed comparison. -/
theorem exists_original_moving_chamber_prescribed_phases
    (G : ℍ ≃ₜ ℍ) (E : D ≃* D') (hImage : G '' C = C')
    (hDeck : ∀ (a : D) x, G (a • x) = E a • G x)
    {J : Type*} (ι : J → BoundaryCutLift Λ F' z')
    (hInj : Injective fun i => boundaryCutLiftComponent Λ F' z' (ι i))
    (u : J → ℝ → C) (v : J → ℝ → C') (hv : ∀ i, Isometry (v i))
    (hRange : ∀ i, range (v i) = range (namedPantsPhysicalAxis Λ F' z' (ι i)))
    (a b t : J → ℝ)
    (hAffine : ∀ i s, G (u i s).val = (v i (a i * s + b i)).val) :
    ∃ H : C ≃ₜ C',
      (∀ (w : D) (x : C),
        (H ⟨w • x.val,pieceDomain_invariant Δ F z w _ x.property⟩).val =
          E w • (H x).val) ∧
      (∀ i s, H (u i s) = v i (a i * s + t i)) ∧
      ∃ x ∈ interior C, ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ C, (H ⟨y,hy⟩).val = G y := by
  obtain ⟨V,hV,⟨p,hp⟩,hFamily⟩ :=
    exists_native_chamber_named_axis_retwist Λ F' hs' hd' z' hz' ι hInj v hv hRange
  obtain ⟨K,_,_,hFix,hEq,hMove⟩ := hFamily (fun i => t i - b i)
  let L : C ≃ₜ C' := G.subtype fun p => by
    rw [← hImage]
    exact G.injective.mem_set_image.symm
  let H := L.trans (K 1)
  have hAction (w : D) (x : C) :
      L ⟨w • x.val,pieceDomain_invariant Δ F z w _ x.property⟩ =
        ⟨E w • (L x).val,pieceDomain_invariant Λ F' z' (E w) _ (L x).property⟩ :=
    Subtype.ext (hDeck w x.val)
  refine ⟨H,?_,?_,?_⟩
  · intro w x
    change (K 1 (L ⟨_,_⟩)).val = E w • (K 1 (L x)).val
    rw [hAction]
    exact congrArg Subtype.val (hEq 1 (E w) (L x))
  · intro i s
    change K 1 (L (u i s)) = _
    rw [show L (u i s) = v i (a i * s + b i) from Subtype.ext (hAffine i s),hMove]
    have he : a i * s + b i + (1 : ℝ) * (t i - b i) = a i * s + t i := by ring
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl,he]
  · obtain ⟨O,hO,hOV⟩ := isOpen_induced_iff.mp hV
    have hpO : p.val ∈ O := (show p ∈ Subtype.val ⁻¹' O from hOV.symm ▸ hp)
    have hpCl : p.val ∈ closure (interior C') := by
      rw [pieceDomain_interior_eq_component Λ F' z' hz']
      exact p.property
    obtain ⟨y,hyO,hyI⟩ := mem_closure_iff_nhds.mp hpCl O (hO.mem_nhds hpO)
    have hI : G '' interior C = interior C' := by rw [G.image_interior,hImage]
    obtain ⟨x,hx,rfl⟩ := hI.symm ▸ hyI
    refine ⟨x,hx,?_⟩
    have hxO : x ∈ G ⁻¹' O := hyO
    filter_upwards [((hO.preimage G.continuous).inter isOpen_interior).mem_nhds ⟨hxO,hx⟩]
      with y hy
    have hyC : y ∈ C := interior_subset hy.2
    have hyV : L ⟨y,hyC⟩ ∈ V :=
      hOV ▸ (show L ⟨y,hyC⟩ ∈ Subtype.val ⁻¹' O from hy.1)
    exact ⟨hyC,congrArg Subtype.val (hFix 1 (L ⟨y,hyC⟩) hyV)⟩

end WP.V5.Local.MarkedReference
