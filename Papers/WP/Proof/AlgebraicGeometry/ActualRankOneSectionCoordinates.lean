import Papers.WP.Proof.AlgebraicGeometry.ActualOpenFrameCoefficients
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineUnitGluing

/-! Read an actual module with local unit frames in its original sections.
The coefficients of the original frames determine the genuine transition
sections on the same opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {U V W : X.Opens} {M : X.Modules}

private abbrev openUnit (U : X.Opens) := SheafOfModules.unit (X.ringCatSheaf.over U)

private abbrev openObject (h : V ≤ U) : Over U := Over.mk (homOfLE h)

/-- The actual chosen unit frame gives a linear isomorphism on every
original subopen of the frame. -/
def actualOpenFrameSections (e : M.over U ≅ openUnit U) (h : V ≤ U) :
    Γ(M, V) ≃ₗ[Γ(X, V)] Γ(X, V) where
  __ := (e.hom.val.app (op (openObject h))).hom
  invFun := e.inv.val.app (op (openObject h))
  left_inv s :=
    congrArg (fun k => (show Γ(M, V) from k.val.app (op (openObject h)) s)) e.hom_inv_id
  right_inv r :=
    congrArg (fun k => (show Γ(X, V) from k.val.app (op (openObject h)) r)) e.inv_hom_id

/-- Restriction of original sections commutes with reading their
coefficients in the same chosen frame. -/
theorem actualOpenFrameSections_restrict (e : M.over U ≅ openUnit U)
    (h : V ≤ U) (k : W ≤ V) (s : Γ(M, V)) :
    actualOpenFrameSections e (k.trans h) (M.val.map (homOfLE k).op s) =
      (X.presheaf.map (homOfLE k).op).hom (actualOpenFrameSections e h s) := by
  let inc : openObject (k.trans h) ⟶ openObject h := Over.homMk (homOfLE k)
  exact PresheafOfModules.naturality_apply e.hom.val inc.op s

/-- The top evaluation of a restricted frame is the original evaluation
on that same open. -/
theorem actualOpenFrameSections_of_restrict (e : M.over U ≅ openUnit U)
    (h : V ≤ U) (s : Γ(M, V)) :
    actualOpenFrameSections (actualOpenFrame_restrict h e) le_rfl s =
      actualOpenFrameSections e h s := by
  rfl

/-- The actual coordinate change from a second frame to a first one on
the genuine intersection of the original opens. -/
def actualOpenFrameTransition {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ openUnit (O i)) (i j : ι) : Γ(X, O i ⊓ O j)ˣ :=
  actualOpenUnitIsoCoefficient
    ((actualOpenFrame_restrict (inf_le_right : O i ⊓ O j ≤ O j) (F j)).symm ≪≫
      actualOpenFrame_restrict (inf_le_left : O i ⊓ O j ≤ O i) (F i))

set_option maxRecDepth 2600 in
set_option maxHeartbeats 900000 in
-- Evaluate the genuine overlap comparison in the two original unit frames.
/-- On every smaller original open the same two frame coefficients
are related by the restriction of their genuine transition unit. -/
theorem actualOpenFrameTransition_sections {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ openUnit (O i)) {i j : ι} (hi : V ≤ O i) (hj : V ≤ O j)
    (s : Γ(M, V)) :
    actualOpenFrameSections (F i) hi s =
      ((X.presheaf.map (homOfLE (le_inf hi hj)).op).hom
        (actualOpenFrameTransition O F i j : Γ(X, O i ⊓ O j))) *
        actualOpenFrameSections (F j) hj s := by
  let e := actualOpenFrame_restrict (inf_le_left : O i ⊓ O j ≤ O i) (F i)
  let d := actualOpenFrame_restrict (inf_le_right : O i ⊓ O j ≤ O j) (F j)
  let r := actualOpenFrameSections (F j) hj s
  let k := le_inf hi hj
  have hm := actualOpenUnitMap_value (d.symm ≪≫ e).hom k r
  change actualOpenFrameSections e k ((actualOpenFrameSections d k).symm r) =
    r * (X.presheaf.map (homOfLE k).op).hom
      (actualOpenFrameTransition O F i j : Γ(X, O i ⊓ O j)) at hm
  have he : actualOpenFrameSections e k s = actualOpenFrameSections (F i) hi s := rfl
  have hd : actualOpenFrameSections d k s = r := rfl
  rw [← hd, LinearEquiv.symm_apply_apply, he, mul_comm] at hm
  exact hm

end WP.AlgebraicGeometry
