import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFrameCoordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingInheritedReframe

/-! Pulling back coordinates of true homogeneous sections through inherited frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite
open scoped DirectSum

namespace Coefficients

variable {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules}
    {ι : Type} (O : ι → X.Opens) (F : Frames M O)
    (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ N) (hO : iSup O = ⊤)

abbrev pulled (i : ι) := f ⁻¹ᵁ O i

local notation "P" => pulled O f
local notation "H" => actualRankOneFrame_pullback O F f b hO
local notation "PB" => actualRankOneSectionRing_pullbackInFrames O F f b hO
local notation "res" => openCoefficientRestriction

private theorem cast_coord {u v : ∀ i j, Γ(X, O i ⊓ O j)} (h : u = v)
    (x : actualZariskiLineSectionRing O u) (i : ι) :
    actualZariskiLineSectionRing_chart O v i (actualZariskiLineSectionRing_congrTransition h x) =
      actualZariskiLineSectionRing_chart O u i x := by
  subst v
  rfl

private theorem cast_grade {u v : ∀ i j, Γ(X, O i ⊓ O j)} (h : u = v) (d : ℕ)
    (x : actualZariskiLineSectionRing O u)
    (hx : x ∈ actualZariskiLineSectionRing_grade O u d) :
    actualZariskiLineSectionRing_congrTransition h x ∈
      actualZariskiLineSectionRing_grade O v d := by
  subst v
  exact hx

theorem pull_grade (d : ℕ) (x : actualZariskiLineSectionRing O (change O F))
    (hx : x ∈ actualZariskiLineSectionRing_grade O (change O F) d) :
    PB x ∈ actualZariskiLineSectionRing_grade P (change P H) d := by
  obtain ⟨u,rfl⟩ := hx
  apply cast_grade P (actualRankOneFrame_pullback_transition O F f b hO).symm
  exact ⟨_,(actualZariskiLineSectionRing_pullback_of O (change O F) f d u).symm⟩

theorem pull_coord {i : ι} {U : X.Opens} (h : U ≤ O i)
    (d : ℕ) (x : actualZariskiLineSectionRing O (change O F))
    (hx : x ∈ actualZariskiLineSectionRing_grade O (change O F) d) :
    coord P H (f.preimage_mono h) (PB x) = f.app U (coord O F h x) := by
  obtain ⟨u,rfl⟩ := hx
  let y := DirectSum.of (actualZariskiLinePowerSections O (change O F)) d u
  let k := le_inf (le_top : U ≤ ⊤) h
  let k' := le_inf (le_top : f ⁻¹ᵁ U ≤ ⊤) (f.preimage_mono h)
  let e := (actualRankOneFrame_pullback_transition O F f b hO).symm
  change res k' (actualZariskiLineSectionRing_chart P (change P H) i
    (actualZariskiLineSectionRing_congrTransition e
      (actualZariskiLineSectionRing_pullback O (change O F) f y))) =
    f.app U (res k (actualZariskiLineSectionRing_chart O (change O F) i y))
  unfold y
  rw [cast_coord, actualZariskiLineSectionRing_pullback_of, actualZariskiLineSectionRing_chart_of,
    actualZariskiLineSectionRing_chart_of]
  exact (ConcreteCategory.congr_hom (f.naturality (homOfLE k).op) (u.val i)).symm

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
