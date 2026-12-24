import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTailMark

/-! The contracted three-pointed component has just one singular point in the total fibre. -/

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

namespace Projection

open Fibre Tail


open WP.Geometry.ComponentStability SepTree.Cutting

attribute [local instance] PointedPrestableFamily.lfp
local notation "o" => IsLocalRing.closedPoint ℂ

theorem singular_outside_tail {C : StableMarkedCurveFamily k g n}
    {G : StableMarkedCurveFamily k g (n + 1)} [IsReduced G.prestable.curve] {t : Fin n}
    (H : Split C t Tail.model G) {z : G.prestable.curve}
    (hz : ¬ SmoothAt G.prestable.projection z) :
    z ∈ Set.range H.i := by
  let _ : Smooth Tail.model.prestable.projection :=
    actualStableTrinionFamily_smooth (𝟙 k) Tail.model
  let V : G.prestable.curve.Opens :=
    ⟨(Set.range H.i)ᶜ,H.i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let _ : Surjective (H.j ∣_ V) := by
    constructor
    intro u
    obtain ⟨w,hw⟩ := (H.cover.symm.le (Set.mem_univ u.val)).resolve_left u.property
    refine ⟨⟨w,show H.j w ∈ V from hw.symm ▸ u.property⟩,?_⟩
    apply Subtype.ext
    let b : ↥(H.j ⁻¹ᵁ V) := ⟨w,show H.j w ∈ V from hw.symm ▸ u.property⟩
    exact (congrArg (fun f : (H.j ⁻¹ᵁ V).toScheme ⟶ G.prestable.curve => f b)
      (morphismRestrict_ι H.j V)).trans hw
  let _ := isIso_of_isClosedImmersion_of_surjective (H.j ∣_ V)
  let j := (H.j ⁻¹ᵁ V).ι ≫ H.j
  let _ : IsOpenImmersion j := by unfold j; rw [← morphismRestrict_ι]; infer_instance
  let _ : Smooth (j ≫ G.prestable.projection) := by
    unfold j
    rw [Category.assoc,H.hj]
    infer_instance
  let _ := RationalGluing.smooth_open_dimension G j
  by_contra h
  obtain ⟨w,hw⟩ := (H.cover.symm.le (Set.mem_univ z)).resolve_left h
  let b : ↥(H.j ⁻¹ᵁ V) := ⟨w,show H.j w ∈ V from hw.symm ▸ h⟩
  have he : j b = z := hw
  apply hz
  rw [← he]
  exact actualSmoothAt_of_etaleLift G.prestable.projection j b
    (smoothAt_of_smooth (j ≫ G.prestable.projection) b)

theorem contracted_node_unique {hr : 2 < 2 * g + n} {C : StableMarkedCurveFamily k g n}
    (B : Lift hr C) (t : Fin n) (ht : B.point = C.prestable.marks t)
    (z w : Point B.source.prestable.curve) (hz : ¬ SmoothAt B.source.prestable.projection (z o))
    (hw : ¬ SmoothAt B.source.prestable.projection (w o))
    (h : z ≫ B.contract = w ≫ B.contract) : z o = w o := by
  obtain ⟨H,hi,-⟩ := B.collision t ht
  obtain ⟨a,ha⟩ := singular_outside_tail H hz
  obtain ⟨b,hb⟩ := singular_outside_tail H hw
  have h' (u) : B.contract (H.i u) = u := by
    rw [← Scheme.Hom.comp_apply,hi]
    rfl
  have e : B.contract (z o) = B.contract (w o) :=
    congrArg (fun f : Point C.prestable.curve => f o) h
  rw [← ha,← hb,h',h'] at e
  rw [← ha,← hb,e]

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
