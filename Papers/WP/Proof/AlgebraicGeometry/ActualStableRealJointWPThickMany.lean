import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickOne

/-! Contraction to any prescribed stable number of labels while retaining the new point. -/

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


theorem two_fibres {S X Y Z : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}
    (a : X ⟶ Y) (b : Y ⟶ Z) (ha : a ≫ q = p) (hb : b ≫ r = q) (x : Point S) :
    fibreMap x a ha ≫ fibreMap x b hb =
      fibreMap x (a ≫ b) (show (a ≫ b) ≫ r = p by rw [Category.assoc,hb,ha]) := by
  apply pullback.hom_ext
  · rw [Category.assoc,fibreMap_fst,← Category.assoc,fibreMap_fst,Category.assoc,fibreMap_fst]
  rw [Category.assoc,fibreMap_snd,fibreMap_snd,fibreMap_snd]

theorem fibre_smooth {S X Y : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S}
    (a : X ⟶ Y) (ha : a ≫ q = p) (x : Point S) [IsIso (fibreMap x a ha)]
    (h : Smooth (pullback.snd p x)) : Smooth (pullback.snd q x) := by
  have h' : pullback.snd q x = inv (fibreMap x a ha) ≫ pullback.snd p x := by
    rw [← fibreMap_snd x a ha,IsIso.inv_hom_id_assoc]
  rw [h']
  infer_instance

theorem keep_mark {m : ℕ} [NeZero m] (hm : 1 < m) (hr : 2 < 2 * g + m)
    (hn : m ≤ n) (A : Family g (n + 1)) [IsAffine A.base] [IsReduced A.base]
    (x : Point A.base) :
    ∃ (B : StableMarkedCurveFamily A.base g m) (w : Fin m ↪ Fin (n + 1))
      (c : A.family.prestable.curve ⟶ B.prestable.curve)
      (hp : c ≫ B.prestable.projection = A.family.prestable.projection)
      (he : A.family.prestable.marks 0 ≫ c = 𝟙 A.base ≫ B.prestable.marks 0),
      w 0 = 0 ∧ (∀ j, A.family.prestable.marks (w j) ≫ c = B.prestable.marks j) ∧
      IsIso ((P x).map (conormalMap (B.prestable.marks 0)
        (A.family.prestable.marks 0) c (𝟙 _) he)) ∧
      ∀ y : Point A.base, Smooth (cartesianStableFamily A.family y).prestable.projection →
        IsIso (fibreMap y c hp) := by
  induction n, hn using Nat.le_induction with
  | base => exact choose_contraction A hr x hm
  | succ n hn ih =>
    obtain ⟨B,w,c,hp,he,hw,hd,hc,hf⟩ := choose_contraction A (by omega) x (by omega)
    let A' : Family g (n + 1) := ⟨A.base,A.noetherian,A.ground,B⟩
    obtain ⟨C,v,b,hq,hh,hv,hd',hc',hf'⟩ := ih A' x
    have h₁ : (c ≫ b) ≫ C.prestable.projection = A.family.prestable.projection := by
      rw [Category.assoc,hq]
      exact hp
    have h₂ : A.family.prestable.marks 0 ≫ c ≫ b = 𝟙 A.base ≫ C.prestable.marks 0 := by
      rw [← Category.assoc,he,Category.id_comp]
      exact hh
    refine ⟨C,v.trans w,c ≫ b,h₁,h₂,?_,?_,?_,?_⟩
    · change w (v 0) = 0
      rw [hv,hw]
    · intro j
      change A.family.prestable.marks (w (v j)) ≫ c ≫ b = _
      rw [← Category.assoc,hd]
      exact hd' j
    · rw [← conormal_post _ _ _ _ _ hh _ he,Functor.map_comp,Functor.map_comp]
      infer_instance
    intro y hy
    let _ := hf y hy
    let _ := hf' y (fibre_smooth c hp y hy)
    rw [← two_fibres c b hp hq y]
    infer_instance

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
