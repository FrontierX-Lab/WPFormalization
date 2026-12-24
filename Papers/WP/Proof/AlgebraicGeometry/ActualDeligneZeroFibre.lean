import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneZeroBaseChange

/-! The geometric fibre of the closed zero scheme agrees with the zero
scheme of the section in the original family after specialization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {X Y Z : Scheme.{0}} {ι : Type}

namespace Vanishing

variable {R T : Type} [CommRing R] [CommRing T] {g n d : ℕ}
    (F : StableMarkedCurveFamily (pt R) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X₀" => F.prestable.curve
variable {S : Scheme.{0}} (U : StableMarkedCurveFamily S g n)
    (p : pt R ⟶ S) (z : pt T ⟶ pt R)

def pointMap :=
  (direct U p z).hom.iso.hom ≫ pullback.fst (cartesianStableFamily U p).prestable.projection z

theorem point_square :
    IsPullback (pointMap U p z) (cartesianStableFamily U (z ≫ p)).prestable.projection
      (cartesianStableFamily U p).prestable.projection z := by
  let e : (cartesianStableFamily U (z ≫ p)).prestable.curve ≅
      pullback (cartesianStableFamily U p).prestable.projection z := (direct U p z).hom.iso
  refine (IsPullback.of_hasPullback _ _).of_iso e.symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id]
    exact (e.inv_hom_id_assoc (pullback.fst _ _)).symm
  · have he : e.hom ≫ pullback.snd (cartesianStableFamily U p).prestable.projection z =
        (cartesianStableFamily U (z ≫ p)).prestable.projection := (direct U p z).hom.hom_over
    rw [Iso.refl_hom, Category.comp_id, ← he]
    exact (e.inv_hom_id_assoc (pullback.snd _ _)).symm

theorem ideal_comp (f : Z ⟶ Y) (g : Y ⟶ X)
    (I : X.IdealSheafData) (J : Y.IdealSheafData) (K : Z.IdealSheafData)
    (h : I.comap g = J) (e : J.comap f = K) :
    I.comap (f ≫ g) = K := by
  rw [Scheme.IdealSheafData.comap_comp, h, e]

theorem ideal_direct (G : StableMarkedCurveFamily (pt T) g n)
    (e : G ≅ cartesianStableFamily F z)
    (v : actualStablePowerPiece F d) (w : actualStablePowerPiece G d)
    (h : forward e.symm (pull F z v.val) = w.val) :
    (ideal F v).comap (e.hom.iso.hom ≫ pullback.fst q z) = ideal G w := by
  have hm := (congrArg (fun a => a ∈ actualStablePowerPiece G d) h).mpr w.property
  have ht := (forward_mem (d := d) e.symm (pull F z v.val)).mp hm
  let t : actualStablePowerPiece (cartesianStableFamily F z) d := ⟨pull F z v.val,ht⟩
  have h₁ := ideal_pull F z v t rfl
  have hv : pull F z v.val = t.val := rfl
  have he := (congrArg (⇑(forward e.symm)) hv.symm).trans h
  have h₂ := ideal_forward (cartesianStableFamily F z) (H := G) e.symm t w he
  exact ideal_comp e.hom.iso.hom (pullback.fst q z) (ideal F v)
    (ideal (cartesianStableFamily F z) t) (ideal G w) h₁ h₂

theorem ideal_specialize (v : actualStablePowerPiece (cartesianStableFamily U p) d)
    (w : actualStablePowerPiece (cartesianStableFamily U (z ≫ p)) d)
    (h : Symbol.specialize U p z v.val = w.val) :
    (ideal (cartesianStableFamily U p) v).comap (pointMap U p z) =
      ideal (cartesianStableFamily U (z ≫ p)) w := by
  rw [Symbol.specialize, RingHom.comp_apply] at h
  exact ideal_direct (cartesianStableFamily U p) z (cartesianStableFamily U (z ≫ p))
    (direct U p z) v w h

theorem zero_square {I : X.IdealSheafData} {J : Y.IdealSheafData} {f : Y ⟶ X}
    (e : I.comap f = J) :
    ∃ g : J.subscheme ⟶ I.subscheme, IsPullback g J.subschemeι I.subschemeι f := by
  subst J
  let i := I.comapIso f
  refine ⟨i.hom ≫ pullback.snd _ _, ?_⟩
  apply IsPullback.flip
  refine (IsPullback.of_hasPullback _ _).of_iso i.symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp [i]
  · simp

theorem fibre_square (v : actualStablePowerPiece (cartesianStableFamily U p) d)
    (w : actualStablePowerPiece (cartesianStableFamily U (z ≫ p)) d)
    (h : Symbol.specialize U p z v.val = w.val) :
    ∃ g, IsPullback g (projection (cartesianStableFamily U (z ≫ p)) w)
      (projection (cartesianStableFamily U p) v) z := by
  obtain ⟨g,hg⟩ := zero_square (ideal_specialize U p z v w h)
  exact ⟨g,hg.paste_vert (point_square U p z)⟩

end Vanishing

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
