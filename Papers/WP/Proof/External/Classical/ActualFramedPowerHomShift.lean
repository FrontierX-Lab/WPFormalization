import Papers.WP.Proof.External.Classical.ActualLineTwistCancellation
import Papers.WP.Proof.Geometry.OriginalExtAmbientTwist
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneEndomorphismUnit

/-! Positive powers identify with the original spaces of multiplication maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts

variable {X : Scheme.{0}} (L : X.Modules)
local notation "𝒪" => SheafOfModules.unit X.ringCatSheaf

variable {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

local notation "P" => columnPower L O F
local notation "E" => actualFramedLinePower_overFrame L O F

open WP.Geometry.ModuleHomSheaf.Gluing

private abbrev μr (d e : ℕ) {U V : X.Opens} (h : V ≤ U)
    (s : Γ(P d, U)) (t : Γ(P e, U)) := powerBilinear_res L O F d e h s t

/-- Multiplication by a variable section of the first power. -/
def powerHomShift (d e : ℕ) : P d ⟶ homSheaf X (P e) (P (d + e)) :=
  globalHomEquiv X _ _
    ((actualBilinearSectionCurry X (P d) (P e) (P (d + e)) (P (d + e))
      (powerBilinear L O F d e) (μr L O F d e)).app ⊤ (𝟙 _))

theorem powerHomShift_apply (d e : ℕ) (V : X.Opens) (s : Γ(P d, V)) (t : Γ(P e, V)) :
    evaluation X (P e) (P (d + e)) V ((powerHomShift L O F d e).app V s) t =
      powerBilinear L O F d e V s t := by
  change powerBilinear L O F d e V ((P d).presheaf.map (𝟙 V).op s) t = _
  rw [op_id, (P d).presheaf.map_id]
  rfl

set_option maxHeartbeats 1800000 in
-- Evaluation at the second generator recovers the first frame coefficient.
private theorem shift_bijective {i : ι} {V : X.Opens} (h : V ≤ O i) (d e : ℕ) :
    Function.Bijective (fun s : Γ(P d, V) => (powerHomShift L O F d e).app V s) := by
  let A := actualOpenFrameSections (E d i) h
  let B := actualOpenFrameSections (E e i) h
  let C := actualOpenFrameSections (E (d + e) i) h
  let R := frameCoefficientEquiv X (P e) (P (d + e)) (E e i) h
  let D := R.trans C
  have hd (s : Γ(P d, V)) : D ((powerHomShift L O F d e).app V s) = A s := by
    change C (evaluation X (P e) (P (d + e)) V
      ((powerHomShift L O F d e).app V s) (B.symm 1)) = _
    rw [powerHomShift_apply]
    refine (powerBilinear_frame L O F h d e s (B.symm 1)).trans ?_
    rw [show actualOpenFrameSections (E e i) h (B.symm 1) = 1 from B.apply_symm_apply _, mul_one]
  constructor
  · intro s t hst
    apply A.injective
    exact (hd s).symm.trans ((congrArg D hst).trans (hd t))
  · intro z
    refine ⟨A.symm (D z), D.injective ?_⟩
    exact (hd _).trans (A.apply_symm_apply _)

set_option maxHeartbeats 1750000 in
-- On every frame subopen the actual multiplication arrow is bijective.
/-- Arbitrary power shifts are isomorphisms of the original module sheaves. -/
def powerHomShiftIso (hO : iSup O = ⊤) (d e : ℕ) : P d ≅ homSheaf X (P e) (P (d + e)) := by
  let I := {p : ι × X.Opens // p.2 ≤ O p.1}
  let U (k : I) := k.val.2
  have hBasis : Opens.IsBasis (Set.range U) := by
    rw [Opens.isBasis_iff_nbhd]
    intro W x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top x)
    exact ⟨W ⊓ O i, ⟨⟨(i, W ⊓ O i), inf_le_right⟩, rfl⟩, ⟨hx, hi⟩, inf_le_left⟩
  let c := powerHomShift L O F d e
  have hc : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map c) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis hBasis
    intro k
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact shift_bijective L O F k.property d e
  have hp : IsIso ((Scheme.Modules.toPresheaf X).map c) := by
    change IsIso ((sheafToPresheaf _ AddCommGrpCat).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map c))
    infer_instance
  let : IsIso c := isIso_of_reflects_iso c (Scheme.Modules.toPresheaf X)
  exact asIso c

/-- The zero power has the intrinsic structure module as its unit. -/
def columnPower_zero (hO : iSup O = ⊤) : P 0 ≅ 𝒪 :=
  powerHomShiftIso L O F hO 0 1 ≪≫ actualRankOneEndomorphismUnitIso (P 1) O hO (E 1)

/-- Twisting a power by any positive power gives their original sum power. -/
def lineTwist_columnPower (hO : iSup O = ⊤) (d e : ℕ) :
    lineTwist (P e) (P d) ≅ P (d + e) :=
  homIso X (Iso.refl (lineDual (P e))) (powerHomShiftIso L O F hO d e) ≪≫
    lineTwist_cancel (P e) O hO (E e) (P (d + e))

end WP.NefFoundations.NativeCuts
