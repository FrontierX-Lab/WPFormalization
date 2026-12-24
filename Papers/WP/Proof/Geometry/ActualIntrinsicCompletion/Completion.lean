import Papers.WP.Proof.Geometry.ActualIntrinsicCompletion.Distance
import Papers.WP.Proof.External.ShortIntrinsicCompletionGeometry
import Mathlib.Topology.MetricSpace.Completion

/-! Completion of the same original open metric identifies all formal
boundary germs and preserves the point map into the original surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set _root_.Topology UniformSpace
universe u v

namespace WP.V5.Stage1.IntrinsicCompletion

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicCompletionGeometry

private def complete_isometry_of_denseRange {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [CompleteSpace Y] (f : X → Y)
    (hIso : Isometry f) (hDense : DenseRange f) : Completion X ≃ᵢ Y := by
  let F := Completion.extension f
  have hF : Isometry F := hIso.completion_extension
  have hClosed : IsClosed (range F) := hF.isClosedEmbedding.isClosed_range
  have hRange : range f ⊆ range F := by
    rintro _ ⟨x,rfl⟩
    exact ⟨↑x,Completion.extension_coe hIso.uniformContinuous x⟩
  have hSurj : Function.Surjective F := fun y => closure_minimal hRange hClosed (hDense y)
  exact ⟨Equiv.ofBijective F ⟨hF.injective,hSurj⟩,hF⟩

@[simp] private theorem complete_isometry_of_denseRange_coe {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [CompleteSpace Y] (f : X → Y)
    (hIso : Isometry f) (hDense : DenseRange f) (x : X) :
    complete_isometry_of_denseRange f hIso hDense (x : Completion X) = f x :=
  Completion.extension_coe hIso.uniformContinuous x

variable {B : BorderedGeometry.{u,v}}

private def piece_interior_homeomorph (P : IntrinsicPiece B) (hC : B.surface.domain = univ) :
    intrinsicInterior P.model ≃ₜ (P.point '' intrinsicInterior P.model) := by
  let f (x : intrinsicInterior P.model) := P.point x.val
  have hI : Function.Injective f := fun x y he =>
    Subtype.ext (P.interior_injective x.property y.property he)
  have hEmb : IsEmbedding f := (IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((intrinsic_piece_point_continuous P).comp continuous_subtype_val)
    hI (intrinsic_piece_interior_isOpenMap P hC)).isEmbedding
  have hEq : range f = P.point '' intrinsicInterior P.model := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  exact hEmb.toHomeomorph.trans (Homeomorph.setCongr hEq)

theorem same_actual_open_image_completion (hC : B.surface.domain = univ) (P Q : IntrinsicPiece B)
    (hNonempty : (intrinsicInterior P.model).Nonempty)
    (hEq : P.point '' intrinsicInterior P.model = Q.point '' intrinsicInterior Q.model) :
    Nonempty (SameImageCompletionData P Q) := by
  let eP := piece_interior_homeomorph P hC
  let eQ := piece_interior_homeomorph Q hC
  let e := eP.trans ((Homeomorph.setCongr hEq).trans eQ.symm)
  have hE (p : intrinsicInterior P.model) : Q.point (e p).val = P.point p.val := by
    change (eQ (e p)).val = (eP p).val
    change (eQ (eQ.symm ((Homeomorph.setCongr hEq) (eP p)))).val = _
    rw [eQ.apply_symm_apply]
    rfl
  have hIso := interior_equiv_isometry P Q e hE
  let I := intrinsicInterior P.model
  let J := intrinsicInterior Q.model
  let : ProperSpace P.model.surface.Point := quotient_surface_proper P.model.surface
  let : ProperSpace Q.model.surface.Point := quotient_surface_proper Q.model.surface
  let f : I → P.model.surface.Point := Subtype.val
  let g : I → Q.model.surface.Point := Subtype.val ∘ e
  have hD₁ : DenseRange f := by
    change Dense (range f)
    rw [show range f = I from Subtype.range_coe_subtype]
    exact quotient_intrinsicInterior_dense P.model hNonempty
  have hJ : J.Nonempty := by
    obtain ⟨x,hx⟩ := hNonempty
    exact ⟨(e ⟨x,hx⟩).val,(e ⟨x,hx⟩).property⟩
  have hD₂ : DenseRange g := by
    change Dense (range g)
    rw [show range g = J from by
      rw [show g = (Subtype.val : J → Q.model.surface.Point) ∘ e from rfl,
        e.surjective.range_comp,Subtype.range_coe_subtype]
      rfl]
    exact quotient_intrinsicInterior_dense Q.model hJ
  have hf : Isometry f := Isometry.of_dist_eq fun _ _ => rfl
  have hg : Isometry g := Isometry.of_dist_eq fun x y => hIso.dist_eq x y
  let FP := complete_isometry_of_denseRange f hf hD₁
  let FQ := complete_isometry_of_denseRange g hg hD₂
  let M := FP.symm.trans FQ
  have hM (x : I) : M x.val = (e x).val := by
    change FQ (FP.symm x.val) = _
    have he : FP (x : Completion I) = x.val := complete_isometry_of_denseRange_coe _ _ _ x
    rw [←he,FP.symm_apply_apply]
    exact complete_isometry_of_denseRange_coe _ _ _ x
  have hAmb : ∀ x, Q.point (M x) = P.point x := by
    let A := {x | Q.point (M x) = P.point x}
    have hA : IsClosed A := isClosed_eq ((intrinsic_piece_point_continuous Q).comp M.continuous)
      (intrinsic_piece_point_continuous P)
    have hSub : I ⊆ A := by
      intro x hx
      change Q.point (M x) = P.point x
      rw [hM ⟨x,hx⟩]
      exact hE ⟨x,hx⟩
    exact fun x => closure_minimal hSub hA (quotient_intrinsicInterior_dense P.model hNonempty x)
  have hInner (x : P.model.surface.Point) : x ∈ I ↔ M x ∈ J := by
    constructor
    · intro hx
      exact (hM ⟨x,hx⟩).symm ▸ (e ⟨x,hx⟩).property
    · intro hx
      let y := e.symm ⟨M x,hx⟩
      have hy : M y.val = M x := by rw [hM y]; exact congrArg Subtype.val (e.apply_symm_apply ⟨M x,hx⟩)
      exact (M.injective hy) ▸ y.property
  refine ⟨⟨M,hAmb,fun x => ?_⟩⟩
  rw [quotient_boundary_eq_compl_interior,quotient_boundary_eq_compl_interior]
  exact not_congr (hInner x)

end WP.V5.Stage1.IntrinsicCompletion
