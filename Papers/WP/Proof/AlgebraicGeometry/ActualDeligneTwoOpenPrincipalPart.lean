import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenGlobalSectionsBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechDifferenceFromH1
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackSections
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenModuleRestriction

/-! A two-open computation of the principal parts of a line inclusion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace JetCover

variable {X : Scheme.{0}} {R : Type} [CommRing R]
    (p : X ⟶ Spec (CommRingCat.of R)) {M N : X.Modules}
    (a : M ⟶ N) (U V : X.Opens) (h : U ⊔ V = ⊤)

private abbrev res (L : X.Modules) {W Z : X.Opens} (k : W ≤ Z) := openModuleRestriction L k

private theorem natural {W Z : X.Opens} (k : W ≤ Z) (s : Γ(M,Z)) :
    a.app W (res M k s) = res N k (a.app Z s) :=
  PresheafOfModules.naturality_apply a.val (homOfLE k).op s

private def two : Bool → X.Opens | false => U | true => V

include h in
private theorem cover : iSup (two U V) = ⊤ := by
  simpa only [iSup_bool_eq, two, sup_comm] using h

include p h in
private theorem glue (s : Γ(M,U)) (t : Γ(M,V))
    (he : res M (inf_le_left : U ⊓ V ≤ U) s = res M inf_le_right t) :
    ∃ x : Γ(M,⊤), res M le_top x = s ∧ res M le_top x = t := by
  let F := (affineGroundModuleSheafFunctor p).obj M
  have he' : actualTwoOpenDifference F (two U V) (s,t) = 0 := sub_eq_zero.mpr he.symm
  exact exists_topSection_of_actualTwoOpenDifference_zero F _ (cover U V h) he'

include p h in
private theorem unique (s t : Γ(M,⊤))
    (hs : res M (le_top : U ≤ ⊤) s = res M le_top t)
    (ht : res M (le_top : V ≤ ⊤) s = res M le_top t) : s = t := by
  let F := (affineGroundModuleSheafFunctor p).obj M
  apply (actualTwoOpenTopSectionsEquivKernel F (two U V) (cover U V h)).injective
  exact Subtype.ext (Prod.ext hs ht)

include p h in
theorem recover (hV : Function.Surjective (a.app V))
    (hD : Function.Injective (a.app (U ⊓ V))) (y : Γ(N,⊤)) (s : Γ(M,U))
    (hs : a.app U s = res N le_top y) : ∃ x : Γ(M,⊤), a.app ⊤ x = y := by
  obtain ⟨t, ht⟩ := hV (res N le_top y)
  have he : res M (inf_le_left : U ⊓ V ≤ U) s = res M inf_le_right t := by
    apply hD
    rw [natural, natural, hs, ht]
    exact (openModuleRestriction_trans N _ _ y).symm.trans (openModuleRestriction_trans N _ _ y)
  obtain ⟨x, hx, hx'⟩ := glue p U V h s t he
  exact ⟨x, unique p U V h _ _ (by rw [← natural, hx, hs]) (by rw [← natural, hx', ht])⟩

include p h in
theorem lift [HasExt.{0} (AdditiveSheaves X)]
    (hM : Subsingleton (((SheafOfModules.toSheaf X.ringCatSheaf).obj M).H 1))
    (hD : Function.Surjective (a.app (U ⊓ V))) (y : Γ(N,U)) :
    ∃ (z : Γ(N,⊤)) (s : Γ(M,U)), res N le_top z = y + a.app U s := by
  obtain ⟨x, hx⟩ := hD (res N inf_le_left y)
  let F := (affineGroundModuleSheafFunctor p).obj M
  obtain ⟨u,v,he⟩ := exists_twoOpenCech_difference_of_nativeH1_zero
    ((forgetCoefficients (J := Opens.grothendieckTopology X)).obj F) hM (two U V) (cover U V h) x
  let s : Γ(M,U) := u
  let t : Γ(M,V) := v
  change res M (inf_le_right : U ⊓ V ≤ V) t - res M (inf_le_left : U ⊓ V ≤ U) s = x at he
  have hc : res N (inf_le_left : U ⊓ V ≤ U) (y + a.app U s) =
      res N inf_le_right (a.app V t) := by
    rw [map_add, ← natural, ← natural, sub_eq_iff_eq_add.mp he]
    rw [map_add, hx]
  obtain ⟨z,hz,_⟩ := glue p U V h _ _ hc
  exact ⟨z,s,hz⟩

end JetCover

end WP.AlgebraicGeometry.MarkedCurves.Deligne
