import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickThree

/-! A contraction preserving the new mark and two old labels on a rational family. -/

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


variable (C : StableMarkedCurveFamily k 0 3) (A : Family 0 (n + 1))
    [IsAffine A.base] [IsReduced A.base] (x : Point A.base)

theorem pair_map (hn : 3 ≤ n) :
    ∃ (w : Fin 3 ↪ Fin (n + 1)) (q : A.family.prestable.curve ⟶ C.prestable.curve)
      (he : A.family.prestable.marks 0 ≫ q = A.ground ≫ C.prestable.marks 0),
      w 0 = 0 ∧ (∀ j, A.family.prestable.marks (w j) ≫ q = A.ground ≫ C.prestable.marks j) ∧
      IsIso ((P x).map (conormalMap (C.prestable.marks 0)
        (A.family.prestable.marks 0) q A.ground he)) ∧
      q ≫ C.prestable.projection = A.family.prestable.projection ≫ A.ground ∧
      ∀ (y : Point A.base), y ≫ A.ground = 𝟙 _ →
        Smooth (cartesianStableFamily A.family y).prestable.projection →
        IsIso (pullback.fst A.family.prestable.projection y ≫ q) := by
  obtain ⟨B,w,c,hp,he,hw,hm,hc,hf⟩ := keep_mark (by decide) (by decide) hn A x
  obtain ⟨a,ha,ht,hm',hi⟩ := to_three C A.ground B
  have hh (j) : A.family.prestable.marks (w j) ≫ c ≫ a = A.ground ≫ C.prestable.marks j := by
    rw [← Category.assoc,hm,hm']
  have hh' := hh 0
  rw [hw] at hh'
  refine ⟨w,c ≫ a,hh',hw,hh,?_,?_,?_⟩
  · rw [← conormal_post _ _ _ _ _ ha _ he,Functor.map_comp,Functor.map_comp]
    infer_instance
  · rw [Category.assoc,ht.w,← Category.assoc,hp]
  intro y hy hs
  let _ := hf y hs
  have H := (IsPullback.of_hasPullback B.prestable.projection y).paste_horiz ht
  have hg : IsIso (y ≫ A.ground) := by rw [hy]; infer_instance
  let _ := H.isIso_fst_of_isIso
  rw [← Category.assoc,← fibreMap_fst y c hp,Category.assoc]
  infer_instance

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
