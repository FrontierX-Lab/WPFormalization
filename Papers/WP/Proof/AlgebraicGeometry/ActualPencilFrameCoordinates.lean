import Papers.WP.Proof.AlgebraicGeometry.ActualPencilChartPowerBasis
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSocleFrame

/-! The two affine pencil bases obtained from a homogeneous frame agree by the
prescribed powers of the actual ratio on the overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.MarkedCurves.SocleCover

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {K : Type} [Field K] {X : Scheme.{0}} {ι κ : Type} (p : X ⟶ Spec (CommRingCat.of K))
    (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "G" => actualAffineSectionRing_grade p O u
local notation "e" => actualAffineSectionRing_gradeInclusion p O u
local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u
local notation "W" => actualZariskiLinePowerSections_chartOpen O u
local notation "R" => actualPositivePowerPencilCoordinate O u

private theorem common_cover (hu : ∀ i j, IsUnit (u i j)) (s t : L 1) :
    D s ⊓ D t ≤ ⨆ i, W s i ⊓ W t i := by
  intro x hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx.1
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx.2
  have hmi : x ∈ O i := (frameOpen O u s i hi).2
  have hmj : x ∈ O j := (frameOpen O u t j hj).2
  have h : x ∈ ((⊤ : X.Opens) ⊓ (O i ⊓ O j)) ⊓ W t j := ⟨⟨trivial, hmi, hmj⟩, hj⟩
  rw [← actualZariskiLinePowerSections_chartOpen_overlap O u t i j (hu i j)] at h
  exact Opens.mem_iSup.mpr ⟨i, hi, h.2⟩

private theorem chart_restrict {s t : L 1} (i : ι) (a : actualAffineSectionRing p O u) :
    res (inf_le_left : W s i ⊓ W t i ≤ W s i) (chart p O u s i a) =
      res (inf_le_right : W s i ⊓ W t i ≤ W t i) (chart p O u t i a) := by
  change res inf_le_left (res (frameOpen O u s i) (actualZariskiLineSectionRing_chart O u i a)) =
    res inf_le_right (res (frameOpen O u t i) (actualZariskiLineSectionRing_chart O u i a))
  rw [res_res, res_res]

private theorem eq_of_product {A : Type} [CommRing A] (x y g S T a : A) (n : ℕ)
    (hS : IsUnit S) (hx : x * S ^ n = a) (hy : y * T ^ n = a) (hg : g * S = T) :
    x = g ^ n * y := by
  apply (hS.pow n).mul_right_cancel
  rw [hx, mul_comm (g ^ n) y, mul_assoc, ← mul_pow, hg, hy]

theorem fraction_matches (hu : ∀ i j, IsUnit (u i j)) (s t : L 1) (n : ℕ) (a : G n) :
    PencilLift.Matches (R s t) n (fraction p O u s n a) (fraction p O u t n a) := by
  let J (i : ι) := W s i ⊓ W t i
  have hj (i : ι) : J i ≤ D s ⊓ D t := inf_le_inf (onWindow O u s i) (onWindow O u t i)
  apply X.sheaf.eq_of_locally_eq' J _ (fun i => homOfLE (hj i)) (common_cover O u hu s t)
  intro i
  let l := res (inf_le_left : J i ≤ W s i)
  let r := res (inf_le_right : J i ≤ W t i)
  have hx := congrArg l (fraction_eval p O u s n a i)
  have hy := congrArg r (fraction_eval p O u t n a i)
  have hg := congrArg l (ratio_window p O u s t i)
  rw [map_mul, map_pow] at hx hy
  rw [map_mul] at hg
  have hco (z : actualAffineSectionRing p O u) :
      l (chart p O u s i z) = r (chart p O u t i z) := chart_restrict p O u i z
  rw [← hco a.val] at hy
  rw [hco (e 1 t)] at hg
  have H := eq_of_product _ _ _ _ _ _ n ((denominator_unit p O u s i).map l) hx hy hg
  change res (hj i) (res inf_le_left (fraction p O u s n a)) =
    res (hj i) (res inf_le_left (R s t) ^ n * res inf_le_right (fraction p O u t n a))
  rw [map_mul, map_pow, res_res, res_res, res_res]
  dsimp only [l, r, restrict] at H
  rw [res_res, res_res, res_res] at H
  exact H

/-- A homogeneous frame gives both affine power bases, with their prescribed gluing. -/
def affineFrame [Finite ι] [X.IsSeparated]
    (hO : ∀ i, IsAffineOpen (O i)) (hu : ∀ i j, IsUnit (u i j)) (s t : L 1)
    (hs : IsAffineOpen (D s)) (ht : IsAffineOpen (D t)) (hc : D s ⊔ D t = ⊤)
    {d : κ → ℕ} {o : κ} (B : Frame K G (e 1 s) (e 1 t) d o) :
    PencilLift.AffineFrame p (PencilLift.fromSections O u hu s t hs ht hc) d o where
  x j := fraction p O u s (d j) (B.generator j)
  y j := fraction p O u t (d j) (B.generator j)
  unitU := primitive_unit p O u s t B s
  unitV := primitive_unit p O u s t B t
  match_on j := fraction_matches p O u hu s t (d j) (B.generator j)
  basisU := chart_basis p O u t s B.swap hO hu
  basisV := chart_basis p O u s t B hO hu

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
