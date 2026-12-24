import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionNatural

/-! Scalar readout commutes with a line map invertible on the testing fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

local notation:max "pt " R:max => Spec (CommRingCat.of R)
namespace Valuation
open Coefficients

variable {X Y : Scheme.{0}} {M M' : X.Modules} {N : Y.Modules}
    {ι κ μ : Type} (O : ι → X.Opens) (F : Frames M O)
    (P : κ → X.Opens) (G : Frames M' P)
    (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ N)
    (c : (Scheme.Modules.pullback f).obj M' ≅ N)
    (T : μ → Y.Opens) (H : Frames N T)
    (hO : iSup O = ⊤) (hP : iSup P = ⊤) (hT : iSup T = ⊤)
    (a : M ⟶ M') (e : (Scheme.Modules.pullback f).map a ≫ c.hom = b.hom)

private theorem entry_id (i : μ) :
    entry T H T H (𝟙 N) (i := i) (j := i) (le_refl _) le_rfl = 1 := by
  let r := actualOpenFrameSections (H i) (le_refl (T i))
  have h := entry_read T H T H (𝟙 N) (i := i) (j := i) (le_refl _) le_rfl (r.symm 1)
  change r (r.symm 1) = _ * r (r.symm 1) at h
  rw [LinearEquiv.apply_symm_apply,mul_one] at h
  exact h.symm

set_option maxHeartbeats 850000 in
-- Check the frame identity separately on each grade of the actual direct sum.
private theorem graded_id (x : actualZariskiLineSectionRing T (change T H)) :
    (gradedMap T H T H (𝟙 N) hT hT).hom x = x := by
  let u := gradedMap T H T H (𝟙 N) hT hT
  have hid (d : ℕ) (z : actualZariskiLineSectionRing T (change T H))
      (hz : z ∈ actualZariskiLineSectionRing_grade T (change T H) d) : u.hom z = z := by
    refine coord_ext T H d (u.hom z) z (u.grade d _ hz) hz ?_
    intro i p hp
    refine ⟨T i,hp,le_rfl,?_⟩
    have he := graded_chart T H T H (𝟙 N) hT hT (i := i) (j := i)
      (le_refl _) le_rfl d z hz
    change _ = entry T H T H (𝟙 N) (i := i) (j := i) (le_refl _) le_rfl ^ d * _ at he
    rw [entry_id,one_pow,one_mul] at he
    exact he
  have hh : u.hom.toRingHom = RingHom.id _ := by
    apply DirectSum.ringHom_ext
    intro d y
    exact hid d _ ⟨y,rfl⟩
  exact RingHom.congr_fun hh x

variable {R D : Type} [CommRing R] [CommRing D]
    (p : X ⟶ pt R) (q : Y ⟶ pt D)

include e in
theorem read_map (x : actualAffineSectionRing p O (change O F)) :
    actualRankOneSectionRing_groundPullbackToFrames P G T H p q f c hP hT
      (groundMap O F P G a hO hP p x) =
    actualRankOneSectionRing_groundPullbackToFrames O F T H p q f b hO hT x := by
  have h := ground_square O F P G f b c T H T H hO hP hT hT a (𝟙 N)
    (e.trans (Category.comp_id _).symm) p q
  exact (h x).symm.trans (graded_id T H hT _)

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
