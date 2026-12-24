import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLineSquare

/-! The graded section maps of a square of lines commute on every original piece. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite

namespace Coefficients

variable {X Y : Scheme.{0}} {M M' : X.Modules} {N N' : Y.Modules}
    {ι κ μ ν : Type} (O : ι → X.Opens) (F : Frames M O)
    (P : κ → X.Opens) (G : Frames M' P)
    (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ N)
    (c : (Scheme.Modules.pullback f).obj M' ≅ N')
    (T : μ → Y.Opens) (H : Frames N T)
    (Q : ν → Y.Opens) (J : Frames N' Q)
    (hO : iSup O = ⊤) (hP : iSup P = ⊤) (hT : iSup T = ⊤) (hQ : iSup Q = ⊤)
    (a : M ⟶ M') (u : N ⟶ N')
    (e : (Scheme.Modules.pullback f).map a ≫ c.hom = b.hom ≫ u)
    {i : ι} {j : κ} {r : μ} {s : ν} {U : X.Opens} {V : Y.Opens}
    (hi : U ≤ O i) (hj : U ≤ P j) (k : V ≤ f ⁻¹ᵁ U) (hr : V ≤ T r) (hs : V ≤ Q s)

local notation "P₁" => actualRankOneSectionRing_pullbackToFrames O F f b hO T H hT
local notation "P₂" => actualRankOneSectionRing_pullbackToFrames P G f c hP Q J hQ
local notation "A" => Graded.hom (gradedMap O F P G a hO hP)
local notation "B" => Graded.hom (gradedMap T H Q J u hT hQ)

include e hi hj k hr in
theorem square_local (d : ℕ) (x : actualZariskiLineSectionRing O (change O F))
    (hx : x ∈ actualZariskiLineSectionRing_grade O (change O F) d) :
    coord Q J hs (B (P₁ x)) = coord Q J hs (P₂ (A x)) := by
  have h₁ := regraded O F f b hO T H hT d x hx
  have h₂ := (gradedMap O F P G a hO hP).grade d x hx
  have h₃ := graded_chart T H Q J u hT hQ hr hs d _ h₁
  have h₄ := pulled_value P G f c hP Q J hQ hj k hs d _ h₂
  refine h₃.trans (Eq.trans ?_ h₄.symm)
  rw [pulled_value O F f b hO T H hT hi k hr d x hx, graded_chart O F P G a hO hP hi hj d x hx,
    map_mul, map_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
  exact congrArg (fun z : Γ(Y,V) => z ^ d * f.appLE U V k (coord O F hi x))
    (entry_square O F P G f b c T H Q J hO hP a u e hi hj k hr hs)

theorem coord_ext (d : ℕ) (x y : actualZariskiLineSectionRing Q (change Q J))
    (hx : x ∈ actualZariskiLineSectionRing_grade Q (change Q J) d)
    (hy : y ∈ actualZariskiLineSectionRing_grade Q (change Q J) d)
    (he : ∀ (j : ν) (p : Y), p ∈ Q j → ∃ (W : Y.Opens) (_ : p ∈ W) (k : W ≤ Q j),
      coord Q J k x = coord Q J k y) : x = y := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  apply congrArg (actualZariskiLineSectionRing_gradeInclusion Q (change Q J) d)
  apply Subtype.ext
  funext j
  apply Y.IsSheaf.section_ext
  intro p hp
  obtain ⟨W,hw,hj,hh⟩ := he j p hp.2
  refine ⟨W,le_inf le_top hj,hw,?_⟩
  change coord Q J hj (DirectSum.of _ d x) = coord Q J hj (DirectSum.of _ d y) at hh
  rw [coord_of,coord_of] at hh
  exact hh

include e in
theorem square_grade (d : ℕ) (x : actualZariskiLineSectionRing O (change O F))
    (hx : x ∈ actualZariskiLineSectionRing_grade O (change O F) d) :
    B (P₁ x) = P₂ (A x) := by
  apply coord_ext Q J d _ _
    ((gradedMap T H Q J u hT hQ).grade d _ (regraded O F f b hO T H hT d x hx))
    (regraded P G f c hP Q J hQ d _ ((gradedMap O F P G a hO hP).grade d x hx))
  intro s p hp
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show f p ∈ iSup O by rw [hO]; trivial)
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show f p ∈ iSup P by rw [hP]; trivial)
  obtain ⟨r,hr⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show p ∈ iSup T by rw [hT]; trivial)
  let W := (f ⁻¹ᵁ (O i ⊓ P j)) ⊓ (T r ⊓ Q s)
  have hs : W ≤ Q s := inf_le_right.trans inf_le_right
  exact ⟨W,⟨⟨hi,hj⟩,hr,hp⟩,hs,square_local O F P G f b c T H Q J hO hP hT hQ a u e
    (i := i) (j := j) (r := r)
    inf_le_left inf_le_right inf_le_left (inf_le_right.trans inf_le_left) hs d x hx⟩

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
