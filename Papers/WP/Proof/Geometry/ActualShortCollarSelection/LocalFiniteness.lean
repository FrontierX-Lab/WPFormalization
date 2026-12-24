import Papers.WP.Proof.Geometry.ActualShortCollarSelection.BufferedFamily
import Papers.WP.Proof.Geometry.ProjectedDisplacementClosed

/-! The original short collar buffers form a locally finite family on a
quotient of arbitrary area. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ShortCollarSelection
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Each bounded displacement neighborhood in the original quotient sees
only finitely many primitive classes. The conjugate picked in an upstairs
neighborhood determines the actual unoriented class uniquely. -/
theorem locallyFinite_classDisplacementImage (R : ℝ) :
    LocallyFinite (fun c : Classes.Primitive Γ => classDisplacementImage Γ c R) := by
  classical
  intro x
  obtain ⟨o,rfl⟩ := OrbitSurface.projection_surjective Γ x
  obtain ⟨U,hU,hfinite⟩ := locallyFinite_deckDisplacementSublevels Γ R o
  obtain ⟨V,hVU,hV,ho⟩ := mem_nhds_iff.mp hU
  let S := {c : Classes.Primitive Γ |
    (classDisplacementImage Γ c R ∩ OrbitSurface.projection Γ '' V).Nonempty}
  let D := {a : Γ | ({z : ℍ | dist z ((a : SL(2, ℝ)) • z) ≤ R} ∩ U).Nonempty}
  have hOpen := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ hV
  refine ⟨OrbitSurface.projection Γ '' V,hOpen.mem_nhds ⟨o,ho,rfl⟩,?_⟩
  have hRep (c : S) : ∃ a : Γ, a * classDeck Γ c.val * a⁻¹ ∈ D := by
    obtain ⟨_,hq,⟨z,hz,rfl⟩⟩ := c.property
    change z ∈ OrbitSurface.projection Γ ⁻¹'
      WP.Geometry.HyperbolicCusps.closedDisplacementImage Γ (classDeck Γ c.val) R at hq
    rw [preimage_closedDisplacementImage] at hq
    obtain ⟨⟨a,b,rfl⟩,ha⟩ := mem_iUnion.mp hq
    exact ⟨b,z,ha,hVU hz⟩
  choose a ha using hRep
  let F : S → D := fun c => ⟨a c * classDeck Γ c.val * (a c)⁻¹,ha c⟩
  have hF : Function.Injective F := by
    intro c d he
    apply Subtype.ext
    have hd : a c * classDeck Γ c.val * (a c)⁻¹ = a d * classDeck Γ d.val * (a d)⁻¹ :=
      congrArg Subtype.val he
    let b := (a d)⁻¹ * a c
    have h : classDeck Γ d.val = b * classDeck Γ c.val * b⁻¹ := by
      calc
        _ = (a d)⁻¹ * (a d * classDeck Γ d.val * (a d)⁻¹) * a d := by group
        _ = (a d)⁻¹ * (a c * classDeck Γ c.val * (a c)⁻¹) * a d := by rw [hd]
        _ = _ := by dsimp only [b]; group
    have hClass := (Classes.class_eq_iff Γ (Classes.representative Γ c.val)
      (Classes.representative Γ d.val)).mpr ⟨deckEquiv Γ b, Or.inl (by
        simpa only [map_mul,map_inv,classDeck,MulEquiv.apply_symm_apply] using congrArg (deckEquiv Γ) h)⟩
    simpa only [Classes.class_representative] using hClass
  let : Finite D := hfinite.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective F hF)

/-- All the original six-b short collar buffers are locally finite even
on the native infinite Budd–Curien source. The index is the full original
length test and uses no finite catalogue. -/
theorem locallyFinite_actual_short_buffers :
    LocallyFinite (fun c : {c : Classes.Primitive Γ // Classes.length Γ c ≤ collarDelta} =>
      classBufferedRegion Γ c.val) := by
  apply ((locallyFinite_classDisplacementImage Γ (1/2)).comp_injective
    (g := fun c : {c : Classes.Primitive Γ // Classes.length Γ c ≤ collarDelta} => c.val)
    Subtype.val_injective).subset
  intro c
  apply (class_buffer_subset_small Γ c.val c.property).trans (image_mono ?_)
  intro z hz
  change dist z ((classDeck Γ c.val : SL(2, ℝ)) • z) ≤ 1/2
  exact (show dist z ((classDeck Γ c.val : SL(2, ℝ)) • z) < 1/2 from hz).le

end WP.V5.Spectral.ShortCollarSelection
