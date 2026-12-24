import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSectionTensor

/-! The conormal of any closed section commutes with local base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)

variable {S X Y : Scheme.{0}} {D : Type} [CommRing D] [IsLocalRing D]

set_option maxHeartbeats 790000 in
-- The local test lands inside a single affine section chart.
theorem local_iso [IsAffine S] (p : X ⟶ S) (q : Y ⟶ aff D)
    (σ : S ⟶ X) (τ : aff D ⟶ Y) (f : Y ⟶ X) (b : aff D ⟶ S)
    [IsClosedImmersion σ] [IsClosedImmersion τ]
    (hs : σ ≫ p = 𝟙 _) (ht : τ ≫ q = 𝟙 _)
    (H : IsPullback f q p b) (hf : τ ≫ f = b ≫ σ) :
    IsIso (conormalMap σ τ f b hf) := by
  let d := IsLocalRing.closedPoint D
  let C := (actualEtaleCommonAffineMarkedRestriction_exists p p σ σ (𝟙 _) hs hs
    (Category.id_comp _) (Category.comp_id _) (b d)).some
  let _ := C.groundOpen
  let _ := C.oldOpen
  have hl : Set.range b ⊆ Set.range C.ground := by
    have hc : d ∈ b ⁻¹ᵁ C.ground.opensRange := ⟨C.point,C.point_eq⟩
    have he := (IsLocalRing.closedPoint_mem_iff _).mp hc
    rintro _ ⟨z,rfl⟩
    change z ∈ b ⁻¹ᵁ C.ground.opensRange
    rw [he]
    exact Set.mem_univ _
  let l := IsOpenImmersion.lift C.ground b hl
  let r := Spec.preimage C.oldGround
  let a := Spec.preimage C.oldMark
  have hr : r ≫ a = 𝟙 C.R := by
    apply Spec.map_injective
    simpa only [r,a,Spec.map_comp,Spec.map_preimage,Spec.map_id] using C.old_section
  let _ : Algebra C.R C.A := r.hom.toAlgebra
  let _ : Algebra C.R D := (Spec.preimage l).hom.toAlgebra
  let ε : C.A →ₐ[C.R] C.R := { __ := a.hom, commutes' := ConcreteCategory.congr_hom hr }
  have hg : Spec.algebraMap C.R C.A = C.oldGround := Spec.map_preimage _
  have hv : Spec.algebraMap C.R D = l := Spec.map_preimage _
  have he : Spec.map (CommRingCat.ofHom ε.toRingHom) = C.oldMark := Spec.map_preimage _
  apply tensor_iso p q σ τ f b hs ht H hf C.ground C.old ε
  · rw [hg]
    exact C.old_over
  · rw [he]
    exact C.old_mark
  rw [hv]
  exact IsOpenImmersion.lift_fac _ _ _

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
