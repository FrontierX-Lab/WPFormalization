import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenResidueSectionLift
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Mathlib.Topology.Connected.Clopen

/-! When every actual global function is a ground constant, the original
nonempty field scheme is connected. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1300000 in
-- Glue the two literal constant sections on the actual complementary opens.
/-- A nonempty original field scheme with only ground constants as global
functions is connected. -/
theorem actualFieldScheme_connected_of_groundConstants_surjective
    {K : Type} [Field K] {X : Scheme.{0}} [Nonempty ↥X]
    (q : X ⟶ Spec (CommRingCat.of K)) (hC : Function.Surjective (constants q)) :
    ConnectedSpace X := by
  let : PreconnectedSpace ↥X := preconnectedSpace_iff_clopen.mpr fun s hs => by
    by_contra! h
    let U : Bool → X.Opens
      | false => ⟨s, hs.2⟩
      | true => ⟨sᶜ, hs.1.isOpen_compl⟩
    have hCov : iSup U = ⊤ := by
      apply top_unique
      intro x _
      by_cases hx : x ∈ s
      · exact Opens.mem_iSup.mpr ⟨false, hx⟩
      · exact Opens.mem_iSup.mpr ⟨true, hx⟩
    have hInf : U false ⊓ U true = ⊥ := by
      apply SetLike.coe_injective
      exact Set.inter_compl_self s
    let : Nonempty (U false) := (Set.nonempty_coe_sort).mpr h.1
    let : Nonempty (U true) := (Set.nonempty_coe_sort).mpr (Set.nonempty_compl.mpr h.2)
    let F := affineGroundStructureModuleSheaf q
    let a : F.obj.obj (op (U false)) × F.obj.obj (op (U true)) :=
      (0, (1 : Γ(X, U true)))
    have hEmpty : Subsingleton Γ(X, (⊥ : X.Opens)) := ⟨fun a b => by
      apply X.IsSheaf.section_ext
      intro x hx
      exact False.elim hx⟩
    have hSub : Subsingleton (F.obj.obj (op (U false ⊓ U true))) := by
      rw [hInf]
      exact hEmpty
    obtain ⟨b, h₀, h₁⟩ := exists_topSection_of_actualTwoOpenDifference_zero F U hCov
      (s := a) (hSub.elim _ _)
    obtain ⟨k, hk⟩ := hC b
    have ht : affineGroundConstants q ⊤ = constants q :=
      congrArg (fun w => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ w) q.appLE_eq_app
    have hRes (i : Bool) : X.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op b =
        affineGroundConstants q (U i) k := by
      rw [← hk, ← ConcreteCategory.comp_apply, ← ht, affineGroundConstants_restrict]
    have hzero : affineGroundConstants q (U false) k = 0 := (hRes false).symm.trans h₀
    have hone : affineGroundConstants q (U true) k = 1 := (hRes true).symm.trans h₁
    have hk0 : k = 0 := (affineGroundConstants q (U false)).hom.injective (by
      rw [map_zero]
      exact hzero)
    rw [hk0, map_zero] at hone
    exact zero_ne_one hone
  exact ⟨inferInstance⟩

end WP.AlgebraicGeometry.MarkedCurves
