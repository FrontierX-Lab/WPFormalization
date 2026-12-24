import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePullbackCoordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCoordinateReframing
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetChartChange

/-! Coordinate identity for arbitrary section pullbacks and arbitrary chosen target frames. -/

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

local notation "P" => pulled O f
local notation "H" => actualRankOneFrame_pullback O F f b hO
local notation "PB" => actualRankOneSectionRing_pullbackInFrames O F f b hO
local notation "res" => openCoefficientRestriction

variable {κ : Type} (T : κ → Y.Opens) (G : Frames N T) (hT : iSup T = ⊤)
    {i : ι} {j : κ} {U : X.Opens} {V : Y.Opens}

local notation "R" => actualRankOneSectionRing_pullbackToFrames O F f b hO T G hT

def multiplier (hi : U ≤ O i) (k : V ≤ f ⁻¹ᵁ U) (hj : V ≤ T j) : Γ(Y,V)ˣ :=
  relative P H T G (k.trans (f.preimage_mono hi)) hj

theorem regraded (d : ℕ) (x : actualZariskiLineSectionRing O (change O F))
    (hx : x ∈ actualZariskiLineSectionRing_grade O (change O F) d) :
    R x ∈ actualZariskiLineSectionRing_grade T (change T G) d :=
  (viaIso P H T G (f.iSup_preimage_eq_top hO) hT (Iso.refl N)).grade d _
    (pull_grade O F f b hO d x hx)

theorem pulled_value (hi : U ≤ O i) (k : V ≤ f ⁻¹ᵁ U) (hj : V ≤ T j)
    (d : ℕ) (x : actualZariskiLineSectionRing O (change O F))
    (hx : x ∈ actualZariskiLineSectionRing_grade O (change O F) d) :
    coord T G hj (R x) = (multiplier O F f b hO T G hi k hj : Γ(Y,V)) ^ d *
      f.appLE U V k (coord O F hi x) := by
  have he := coord_reframe P H T G (f.iSup_preimage_eq_top hO) hT
    (k.trans (f.preimage_mono hi)) hj d (PB x) (pull_grade O F f b hO d x hx)
  rw [← coordinate_restrict P H (f.preimage_mono hi) k,
    pull_coord O F f b hO hi d x hx] at he
  exact he

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
