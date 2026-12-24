import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneZeroTest

/-! The ideal of a power section in any finite affine frame cover commutes
with arbitrary quasi-compact base changes and changes of frames. -/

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
theorem comap_on_tests (I : X.IdealSheafData) (J : Y.IdealSheafData)
    (f : Y ⟶ X) (h : ∀ {Z : Scheme.{0}} (g : Z ⟶ Y) [QuasiCompact g],
      I ≤ (g ≫ f).ker ↔ J ≤ g.ker) : I.comap f = J := by
  apply le_antisymm
  · rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
    apply (h J.subschemeι).mpr
    rw [Scheme.IdealSheafData.ker_subschemeι]
  · rw [← (I.comap f).ker_subschemeι]
    apply (h _).mp
    exact I.le_map_comap f

variable {d : ℕ} (O : ι → X.Opens)
variable {M : X.Modules} {N : Y.Modules} {κ : Type}
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (P : κ → Y.Opens)
    (G : ∀ i, N.over (P i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (P i)))
    (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ N)
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)

local notation "src" => actualZariskiLinePowerSections O (frameUnit O F)
local notation "tgt" => actualZariskiLinePowerSections P (frameUnit P G)

variable [Finite ι] [Finite κ] [∀ i, IsAffineHom (W O i).ι] [∀ j, IsAffineHom (W P j).ι]
    [QuasiCompact f]

set_option maxHeartbeats 1000000 in
-- Compare the two paths after testing on the inherited frames of a closed subscheme.
theorem zero_natural (t : src d) (v : tgt d)
    (hA : ∀ i, IsAffineOpen (W O i)) (hB : ∀ i, IsAffineOpen (W P i))
    (he : actualRankOneSectionRing_pullbackToFrames O F f b hO P G hP
      (DirectSum.of src d t) = DirectSum.of tgt d v) :
    (zeroIdeal O (frameUnit O F) t hA).comap f = zeroIdeal P (frameUnit P G) v hB := by
  apply comap_on_tests
  intro Z g hg
  let Q (i) := g ⁻¹ᵁ P i
  let e := Iso.refl ((Scheme.Modules.pullback g).obj N)
  let H := actualRankOneFrame_pullback P G g e hP
  have hQ : iSup Q = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show g z ∈ iSup P from hP ▸ Opens.mem_top _)
    exact Opens.mem_iSup.mpr ⟨i,hi⟩
  let a := ((Scheme.Modules.pullbackComp g f).app M).symm ≪≫
    (Scheme.Modules.pullback g).mapIso b ≪≫ e
  have hcomp := actualRankOneSectionRing_pullbackToFrames_comp O F f b hO P G hP g e Q H hQ
  rw [zero_test O F Q H (g ≫ f) a hO hQ, zero_test P G Q H g e hP hQ]
  have hh := RingHom.congr_fun hcomp (DirectSum.of src d t)
  rw [RingHom.comp_apply, he] at hh
  exact iff_of_eq (congrArg (· = 0) hh.symm)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
