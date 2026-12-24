import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchBlocks

/-! The two coefficients of a nodal pullback are independent of the chosen fibre chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.UniversalSmoothing.GRR

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
local notation "k" => Spec (CommRingCat.of K)
local notation:max "pt " A:max => Spec (CommRingCat.of A)

namespace Pinch
variable {g n : ℕ} {C D : StableMarkedCurveFamily (pt K) g (n + 2)}
    [IsAlgClosed K] (P : Pair C) (Q : Pair D) {U V : Scheme.{0}}
    (u : P.Y ≅ U) (v : Q.Y ≅ V) (a : Oriented P Q)

def changeNode : U ≅ V := u.symm ≪≫ a.val.iso ≪≫ v

omit [IsAlgClosed K] in
theorem changeNode_inv :
    v.hom ≫ (changeNode P Q u v a).inv = a.val.iso.inv ≫ u.hom := by
  simp only [changeNode,Iso.trans_inv,Iso.symm_inv,Category.assoc,Iso.hom_inv_id_assoc]

theorem changeNode_point :
    (Q.base ≫ v.hom) ≫ (changeNode P Q u v a).inv = P.base ≫ u.hom := by
  rw [Category.assoc,changeNode_inv,← Category.assoc,ordered_inv_base]

def chartCarry : conormal (P.base ≫ u.hom) ⟶ conormal (Q.base ≫ v.hom) :=
  along _ _ (changeNode P Q u v a).inv (changeNode_point P Q u v a)

theorem chartCarry_hom :
    chartCarry P Q u v a ≫ (toChart Q v).hom = (toChart P u).hom ≫ carry P Q a := by
  rw [chart_hom,chart_hom]
  exact along_square (P.base ≫ u.hom) (Q.base ≫ v.hom) P.base Q.base
    (changeNode P Q u v a).inv u.hom v.hom a.val.iso.inv
    (changeNode_point P Q u v a) rfl rfl (ordered_inv_base P Q a)
    (changeNode_inv P Q u v a)

def chartBlocks : markedCotangent C 0 ⊞ markedCotangent C 1 ⟶
    markedCotangent D 0 ⊞ markedCotangent D 1 :=
  (chartCotangent P u).inv ≫ chartCarry P Q u v a ≫ (chartCotangent Q v).hom

theorem chart_blocks : chartBlocks P Q u v a = blocks P Q a := by
  unfold chartBlocks chartCotangent blocks
  simp only [Iso.trans_inv,Iso.trans_hom,Category.assoc (obj := (pt K).Modules)]
  rw [← Category.assoc (chartCarry P Q u v a),chartCarry_hom,
    Category.assoc (toChart P u).hom,Iso.inv_hom_id_assoc]

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
