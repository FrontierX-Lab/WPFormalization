import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraphStructure

/-! A compatible contraction of the fresh section over a fixed-fibre comparison. -/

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


open Position


variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (i : Index Z)
    {x : Model d} {C : StableMarkedCurveFamily k g n}
    (u : P.curve (F.onIndex i) x ⟶ C)
    {U : Scheme.{0}} (m : U ⟶ (F i).chart.W) (b : U ⟶ k)

set_option maxHeartbeats 720000 in
-- The two Cartesian comparison squares are pasted before identifying each fixed fibre.
theorem graph (hm : m ≫ (F i).chart.span.right = b ≫ (P (F.onIndex i)).coordinates.point x) :
    Nonempty (Graph F i u m b) := by
  let L := (F i).chart.span
  let _ := reduced_piece Q i
  obtain ⟨v,hv,hp,hc⟩ := bridge L u m b hm
  let σ := mark hr (Q.family i)
  let s := hc.lift ((m ≫ L.left) ≫ σ) (𝟙 _) (by
    rw [Category.assoc,show σ ≫ (old (stableSystem hr) Q i).family.prestable.projection =
      _ from mark_base hr _]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  refine ⟨⟨_,s,hc.lift_snd _ _ _,hc,hc.lift_fst _ _ _,?_⟩⟩
  intro z hz h a ha t ht ht'
  subst x
  have h₁ : (t ≫ v) ≫ L.toRight = u.iso.inv ≫ pullback.fst _ _ := by
    rw [Category.assoc,hv,← Category.assoc,ht,Category.id_comp]
    rfl
  have h₂ : (t ≫ v) ≫ L.projection = u.iso.inv ≫ pullback.snd _ _ ≫ (F i).point z := by
    rw [Category.assoc,hp,← Category.assoc,ht',Category.assoc,ha,← Category.assoc u.iso.inv]
    exact congrArg (· ≫ (F i).point z) u.symm.hom_over.symm
  rw [← Category.assoc]
  have he := reindexed_left L ((F i).left _ hz) ((F i).right _ hz) u.iso.inv (t ≫ v) h₁ h₂
  rw [he]
  have hu : eqToHom (congrArg (P.curve (F.onIndex i)) (rfl : F.onChart i z = _)) ≫ u = u :=
    Category.id_comp _
  unfold overPoint
  rw [hu,← Category.assoc u.iso.inv]
  rfl

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
