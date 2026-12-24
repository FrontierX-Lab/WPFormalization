import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePowerInFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTwoOpenPrincipalPart

/-! The section quotient by the old logarithmic power on a shared cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite TopologicalSpace WP.AlgebraicGeometry.AffineH1
open scoped DirectSum

namespace Coefficients

variable {X : Scheme.{0}} {M N : X.Modules} {ι : Type} (O : ι → X.Opens)

variable (F : Frames M O) (G : Frames N O) (a : M ⟶ N)

local notation "res" => openCoefficientRestriction

variable {R : Type} [CommRing R] (p : X ⟶ Spec (CommRingCat.of R))
    {U : X.Opens} {i : ι} (hi : U ≤ O i) (t : Γ(X,U))
    (ht : ∃ w : Γ(X,U), IsUnit w ∧ res hi (value O F G a i) = w * t)
    (V : X.Opens) (h : U ⊔ V = ⊤)
    (off : ∀ j, IsUnit (res (inf_le_right : V ⊓ O j ≤ O j) (value O F G a j)))
    (d : ℕ)

local notation "b" => powerInFrames O F G a d

include off in
private theorem bijective {W : X.Opens} (k : W ≤ V) : Function.Bijective ((b).app W) := by
  apply powerSheafMap_bijective
  intro j
  have hu := (off j).map (res (inf_le_inf_right (O j) k))
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans] at hu
  exact hu

local notation "Old" => actualZariskiLinePowerSections O (change O F)
local notation "New" => actualZariskiLinePowerSections O (change O G)
local notation "readAt" => coord O G hi

include p h off ht in
theorem common_recover (y : New d) (hy : t ^ d ∣ readAt (DirectSum.of New d y)) :
    ∃ x : Old d,
      mapInFrames O F G a (DirectSum.of Old d x) = DirectSum.of New d y := by
  have hV := bijective O F G a V off d le_rfl
  have hD := bijective O F G a V off d (inf_le_right : U ⊓ V ≤ V)
  obtain ⟨w, hw, he⟩ := ht
  obtain ⟨z, hz⟩ := hy
  obtain ⟨r, hr⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp (hw.pow d)).2 z
  change w ^ d * r = z at hr
  let s := (powerFrame O F d hi).symm r
  have hs : (b).app U s = openModuleRestriction (powers O G d) le_top y := by
    apply (powerFrame O G d hi).injective
    rw [powerFrame_app, powerFrame_global, he, mul_pow, hz]
    unfold s
    rw [LinearEquiv.apply_symm_apply, mul_comm (w ^ d), mul_assoc, hr]
  obtain ⟨x, hx⟩ := JetCover.recover p b U V h hV.2 hD.1 y s hs
  exact ⟨x, (powerInFrames_global O F G a d x).trans (congrArg (DirectSum.of New d) hx)⟩

include p h off ht in
theorem common_lift [HasExt.{0} (AdditiveSheaves X)]
    (hM : Subsingleton (((SheafOfModules.toSheaf X.ringCatSheaf).obj (powers O F d)).H 1))
    (q : Γ(X,U)) :
    ∃ y : New d, t ^ d ∣ readAt (DirectSum.of New d y) - q := by
  have hD := bijective O F G a V off d (inf_le_right : U ⊓ V ≤ V)
  obtain ⟨w, _, he⟩ := ht
  obtain ⟨z, s, hz⟩ := JetCover.lift p b U V h hM hD.2 ((powerFrame O G d hi).symm q)
  refine ⟨z, ?_⟩
  rw [← powerFrame_global, hz, map_add, LinearEquiv.apply_symm_apply, add_sub_cancel_left,
    powerFrame_app, he]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_mul_left t w) d) _

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
