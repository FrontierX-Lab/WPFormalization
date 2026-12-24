import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSocleFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilRatioPowers

/-! The actual Proj coordinates and the two compatible lists of generators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {o : ι} {K : Type} [Field K]
    {A : Type} [CommRing A] [Algebra K A] {G : ℕ → Submodule K A}
    {s t : A}
namespace Frame

variable (B : Frame K G s t d o)


variable [GradedAlgebra G]

open PencilLift WP.AlgebraicGeometry.CurveGenus
variable (hs : s ∈ G 1) (ht : t ∈ G 1)

theorem gluing_inv :
    left (Proj.basicOpen G t) (Proj.basicOpen G s)
        (Proj.awayToSection G t (Away.mk G ht 1 s (by simpa using hs))) *
      right (Proj.basicOpen G t) (Proj.basicOpen G s)
        (Proj.awayToSection G s (Away.mk G hs 1 t (by simpa using ht))) = 1 := by
  let e := (Proj.basicOpen_mul G t s).symm
  let L := section_res hs (rfl : t * s = t * s) e inf_le_left
  let R := section_res ht (mul_comm t s) e inf_le_right
  exact (congrArg₂ (· * ·) (L _) (R _)).trans (by
    rw [← map_mul, ← map_mul, ratio_inv, map_one, map_one])

theorem gluing_matches (n : ℕ) (v : A) (hv : v ∈ G n) :
    Matches (Proj.awayToSection G t (Away.mk G ht 1 s (by simpa using hs))) n
      (Proj.awayToSection G t (Away.mk G ht n v (by simpa using hv)))
      (Proj.awayToSection G s (Away.mk G hs n v (by simpa using hv))) := by
  let e := (Proj.basicOpen_mul G t s).symm
  let L := section_res hs (rfl : t * s = t * s) e inf_le_left
  let R := section_res ht (mul_comm t s) e inf_le_right
  refine (L (Away.mk G ht n v (by simpa using hv))).trans ?_
  rw [ratio_cross hs ht n v hv, map_mul, map_pow, map_mul, map_pow, ← L, ← R]

variable [Finite ι]

def coordinates (B : Frame K G s t d o) (hs : s ∈ G 1) (ht : t ∈ G 1) :
    Coordinates (Proj G) where
  U := Proj.basicOpen G t
  V := Proj.basicOpen G s
  g := Proj.awayToSection G t (Away.mk G ht 1 s (by simpa using hs))
  f := Proj.awayToSection G s (Away.mk G hs 1 t (by simpa using ht))
  affineU := Proj.isAffineOpen_basicOpen G t ht Nat.one_pos
  affineV := Proj.isAffineOpen_basicOpen G s hs Nat.one_pos
  cover := B.cover
  basicU := ratio_basic hs ht
  basicV := ratio_basic ht hs
  reciprocal := gluing_inv hs ht

omit [Finite ι] in
theorem unit_dehom :
    Proj.awayToSection G t (Away.mk G ht (d o) (B.v o) (by simpa using B.mem o)) = 1 := by
  have h : Away.mk G ht (d o) (B.v o) (by simpa using B.mem o) = 1 := by
    apply HomogeneousLocalization.val_injective
    simp only [Away.val_mk, val_one, B.degree_zero, B.unit, pow_zero]
    exact Localization.mk_one
  rw [h, map_one]

def onProj (B : Frame K G s t d o) (hs : s ∈ G 1) (ht : t ∈ G 1) :
    AffineFrame (gradedProjToCoefficients G) (B.coordinates hs ht) d o where
  x i := Proj.awayToSection G t (Away.mk G ht (d i) (B.v i) (by simpa using B.mem i))
  y i := Proj.awayToSection G s (Away.mk G hs (d i) (B.v i) (by simpa using B.mem i))
  unitU := B.unit_dehom ht
  unitV := B.swap.unit_dehom hs
  match_on i := gluing_matches hs ht (d i) (B.v i) (B.mem i)
  basisU := B.chart_basis hs ht
  basisV := B.swap.chart_basis ht hs

end Frame

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
