import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailOrderedPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailSectionMarks

/-! The actual geometric fibre at a collision splits with the original ordered trinion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Tail

open WP.Geometry.Prestable Clutch.Contract
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

variable {S : Scheme.{0}} {g n : ℕ} {F : StableMarkedCurveFamily S g n}
    {D : StableMarkedCurveFamily S 0 3} {G : StableMarkedCurveFamily S g (n + 1)} {t : Fin n}

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open SepTree.Cutting StableMarkedFamilyOver

variable {K : Type} [Field K]
local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)
local notation "L" => projectiveLine K
local notation "π" => NonzeroProjectiveLine.lineStructureMorphism K
local notation "C" => complexTrinionStableFamily (𝟙 (pt ℂ))

set_option maxHeartbeats 1300000 in
-- Normalize the fibre line after constructing the actual two pieces of the source.
theorem collision_split [IsAlgClosed K]
    (A : M g (n + 1)) [IsAffine A.base] [IsReduced A.base] (hr : 2 < 2 * g + n)
    (t : Fin n) (x : pt K ⟶ A.base)
    (hx : x ≫ A.family.prestable.marks 0 ≫ ((@system g n g n hr).obj A).c =
      x ≫ ((@system g n g n hr).obj A).old.prestable.marks t) :
    let E := (@system g n g n hr).obj A
    let R := cartesianStableFamily A.family x
    let B := cartesianStableFamily E.old x
    let c := fibreMap x E.c E.over_base
    ∃ H : Split B t (cartesianStableFamily C (x ≫ A.ground)) R, H.i ≫ c = 𝟙 _ := by
  intro E R B c
  let T := cartesianStableFamily C (x ≫ A.ground)
  obtain ⟨i,j,u,v,b,hi,hi',hj,_,J,hc,hp,hu,hv,hb,hu',hv',huv,hub,hvb⟩ :=
    collision_attachment A hr t x hx
  obtain ⟨e,he,he₀,he₁,he₂⟩ := ordered_points (x ≫ A.ground) u v b hu hv hb huv hub hvb
  have hbase : c ≫ B.prestable.projection = R.prestable.projection :=
    fibreMap_snd x E.c E.over_base
  refine ⟨⟨i,e.hom ≫ j,?_,?_,hi',inferInstance,?_,?_,?_,?_,?_⟩,hi⟩
  · rw [← hbase, ← Category.assoc, hi, Category.id_comp]
  · rw [Category.assoc,hp,he]
  · have h : IsPullback (𝟙 (pt K)) (T.prestable.marks 2) b e.hom :=
      IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans he₂.symm⟩
    have H' := h.paste_horiz J
    rw [Category.id_comp] at H'
    exact H'
  · have hr' : Set.range (e.hom ≫ j) = Set.range j := by
      ext z
      constructor
      · rintro ⟨w,rfl⟩
        exact ⟨e.hom w,rfl⟩
      rintro ⟨w,rfl⟩
      obtain ⟨a,rfl⟩ := e.hom.surjective w
      exact ⟨a,rfl⟩
    rw [hr']
    exact hc
  · rw [← Category.assoc, he₀]
    exact hu'.symm
  · rw [← Category.assoc, he₁]
    exact hv'.symm
  exact residual_marks E (system_away g n g n hr A) t x hx i hi

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Tail
