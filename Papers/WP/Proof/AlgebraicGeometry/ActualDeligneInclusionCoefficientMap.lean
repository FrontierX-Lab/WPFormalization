import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFrameCoordinate

/-! Multiplication of homogeneous coordinates by powers of a line map coefficient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite
open scoped DirectSum

namespace Coefficients

variable {X : Scheme.{0}} {M N : X.Modules} {ι : Type} (O : ι → X.Opens)

variable (F : Frames M O) (G : Frames N O) (a : M ⟶ N)

theorem ring_coord (u v : ∀ i j, Γ(X, O i ⊓ O j)) (c : ∀ i, Γ(X, O i))
    (h : ∀ i j, openCoefficientRestriction (inf_le_left : O i ⊓ O j ≤ O i) (c i) * u i j =
      v i j * openCoefficientRestriction (inf_le_right : O i ⊓ O j ≤ O j) (c j))
    {i : ι} {V : X.Opens} (hi : V ≤ O i) (d : ℕ)
    (x : actualZariskiLineSectionRing O u) (hx : x ∈ actualZariskiLineSectionRing_grade O u d) :
    let k := le_inf (le_top : V ≤ ⊤) hi
    openCoefficientRestriction k
      (actualZariskiLineSectionRing_chart O v i (ringMap O u v c h x)) =
    openCoefficientRestriction hi (c i) ^ d *
      openCoefficientRestriction k (actualZariskiLineSectionRing_chart O u i x) := by
  obtain ⟨s, rfl⟩ := hx
  let k := le_inf (le_top : V ≤ ⊤) hi
  let a := DirectSum.of (actualZariskiLinePowerSections O u) d s
  change openCoefficientRestriction k
    (actualZariskiLineSectionRing_chart O v i (ringMap O u v c h a)) =
    openCoefficientRestriction hi (c i) ^ d *
      openCoefficientRestriction k (actualZariskiLineSectionRing_chart O u i a)
  rw [ringMap_of, actualZariskiLineSectionRing_chart_of, actualZariskiLineSectionRing_chart_of]
  let j : ⊤ ⊓ O i ≤ O i := inf_le_right
  change openCoefficientRestriction k (openCoefficientRestriction j (c i) ^ d * s.val i) = _
  rw [map_mul, map_pow, ← RingHom.comp_apply, ← openCoefficientRestriction_trans]

theorem frame_coord {i : ι} {V : X.Opens} (hi : V ≤ O i) (d : ℕ)
    (x : actualZariskiLineSectionRing O (change O F))
    (hx : x ∈ actualZariskiLineSectionRing_grade O (change O F) d) :
    coord O G hi ((viaFrames O F a G).hom x) =
      openCoefficientRestriction hi (value O F G a i) ^ d * coord O F hi x := by
  unfold viaFrames mapInFrames algebraMapOf
  exact ring_coord O _ _ _ _ hi d x hx

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
