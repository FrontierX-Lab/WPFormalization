import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickCollapse

/-! A one-point contraction preserves regularity and the fibre off its centre. -/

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



namespace Tail


open SepTree.Cutting
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
local notation "P" => Scheme.Modules.pullback



open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ComponentStability WP.AlgebraicGeometry.CurveGenus
open Fibre
local notation "o" => IsLocalRing.closedPoint ℂ


variable {hr : 2 < 2 * g + n} {F : StableMarkedCurveFamily k g n}
    (B : Lift hr F) (p : Point B.source.prestable.curve)
    (hs : SmoothAt B.source.prestable.projection (p o))

variable (hp : p ≫ B.source.prestable.projection = 𝟙 _)
    (hne : p ≫ B.contract ≠ B.point)

include hp hne in
theorem off_centre (w : k) : B.contract (p w) ∉ Set.range B.point := by
  let _ := F.prestable.proper
  have hv : (p ≫ B.contract) ≫ F.prestable.projection = 𝟙 _ := by
    rw [Category.assoc,B.over_base,hp]
  exact avoid_mark F.prestable.projection B.point _ B.section_eq hv (𝟙 k)
    (by simpa using Ne.symm hne) w

include hp hne hs in
theorem off_regular :
    SmoothAt F.prestable.projection ((p ≫ B.contract) o) := by
  let _ := centre_closed B
  let _ := chart_reduced F
  let U : F.prestable.curve.Opens :=
    ⟨(Set.range B.point)ᶜ,B.point.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let V := B.contract ⁻¹ᵁ U
  have : IsIso (B.contract ∣_ U) := Bridge.iso_off B.away (Bridge.ontoOff_of_away B.away)
  have : IsOpenImmersion (V.ι ≫ B.contract) := by
    rw [← morphismRestrict_ι]
    infer_instance
  let t : V := ⟨p o, off_centre B p hp hne o⟩
  obtain ⟨Y,j,hj,y,hy,hY⟩ :=
    smoothAt_openImmersion B.source.prestable.projection V.ι (x := t) hs
  refine ⟨Y,j ≫ V.ι ≫ B.contract,inferInstance,y,?_,?_⟩
  · rw [Scheme.Hom.comp_apply,hy]
    rfl
  rw [Category.assoc,Category.assoc,B.over_base]
  exact hY

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
