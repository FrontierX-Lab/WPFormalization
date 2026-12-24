import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickChoice

/-! Contractions remain unramified at a prescribed mark. -/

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

local notation "o" => IsLocalRing.closedPoint ℂ

variable {F : StableMarkedCurveFamily k g n} {D : StableMarkedCurveFamily k 0 3}
    {G : StableMarkedCurveFamily k g (n + 1)} {t : Fin n}
    (H : Split F t D G)


variable [NeZero n] (A : Family g (n + 1)) [IsAffine A.base] [IsReduced A.base]
    (hr : 2 < 2 * g + n) (x : Point A.base)


open SepTree.Cutting
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

local notation "P" => Scheme.Modules.pullback

omit [NeZero n] [IsAffine A.base] [IsReduced A.base] in
include hr in
theorem keep_iso (D : Drop A.family) (y : Point A.base)
    (h : Smooth (cartesianStableFamily A.family y).prestable.projection) :
    IsIso (fibreMap y D.c D.over_base) := by
  apply D.keeps ℂ y
  exact Submersion.keeps (A := A) hr (SmoothingDensity.good A.family).ι
    (SmoothingDensity.good_smooth A.family)
    ⟨_,Submersion.good_of_smooth A.family y h⟩

include hr in
theorem choose_contraction (hn : 1 < n) :
    ∃ (B : StableMarkedCurveFamily A.base g n) (w : Fin n ↪ Fin (n + 1))
      (c : A.family.prestable.curve ⟶ B.prestable.curve)
      (hp : c ≫ B.prestable.projection = A.family.prestable.projection)
      (he : A.family.prestable.marks 0 ≫ c = 𝟙 A.base ≫ B.prestable.marks 0),
      w 0 = 0 ∧ (∀ j, A.family.prestable.marks (w j) ≫ c = B.prestable.marks j) ∧
      IsIso ((P x).map (conormalMap (B.prestable.marks 0)
        (A.family.prestable.marks 0) c (𝟙 _) he)) ∧
      ∀ y : Point A.base, Smooth (cartesianStableFamily A.family y).prestable.projection →
        IsIso (fibreMap y c hp) := by
  obtain ⟨i,hi⟩ := choose_old A hr x hn
  let A' := exchanging A i
  let D := drop hr A'
  let w := (Fin.succEmb n).trans (exchange i).toEmbedding
  have hw : w 0 = 0 := exchange_one i
  have hm (j : Fin n) : A.family.prestable.marks (w j) ≫ D.c =
      D.old.prestable.marks j := D.marks j
  have he : A.family.prestable.marks 0 ≫ D.c = 𝟙 A.base ≫ D.old.prestable.marks 0 := by
    have h := hm 0
    rw [hw] at h
    exact h.trans (Category.id_comp _).symm
  refine ⟨D.old,w,D.c,D.over_base,he,hw,hm,?_,fun y hy => keep_iso A' hr D y hy⟩
  have hu : IsIso ((P x).map (conormalMap (D.old.prestable.marks 0)
      (A.family.prestable.marks (w 0)) D.c (𝟙 _) ((hm 0).trans (Category.id_comp _).symm))) :=
    Clutch.Contract.nonzero A' hr 0 x hi
  suffices ∀ j : Fin (n + 1),
      ∀ hj : A.family.prestable.marks j ≫ D.c = 𝟙 A.base ≫ D.old.prestable.marks 0,
      j = 0 → IsIso ((P x).map (conormalMap (D.old.prestable.marks 0)
        (A.family.prestable.marks j) D.c (𝟙 _) hj)) →
      IsIso ((P x).map (conormalMap (D.old.prestable.marks 0)
        (A.family.prestable.marks 0) D.c (𝟙 _) he)) from this _ _ hw hu
  rintro _ _ rfl
  exact id

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
