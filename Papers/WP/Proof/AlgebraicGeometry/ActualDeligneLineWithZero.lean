import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneComponentPairing
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPositiveGenusLogarithmicZero
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLineNormalizedComponentCover

/-! Transfer an actual section vanishing at a rational point to the
inherited frames of any positive logarithmic power. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {K : Type} [Field K] {g n k d e r : ℕ}
    (F : StableMarkedCurveFamily (pt K) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve

local notation "nv" => actualZariskiLinePowerSections_nonvanishing (opens F) (units F)
local notation "O" => opens F
local notation "U" => units F
local notation "W₀" => W (opens F)
local notation "res" => openCoefficientRestriction

variable (p : pt K ⟶ F.prestable.curve) {m : ℕ} {V T : F.prestable.curve.Opens}
    {i j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size}

variable (a : pointed F p (r + 1) ⟶ power F 1)

variable {Y : Scheme.{0}} (f : Y ⟶ F.prestable.curve)
local notation "R" => charts F f
local notation "B" => actualZariskiGluedLine_restrictTransition (opens F) (units F) f
local notation "away" => actualZariskiLinePowerSections_nonvanishing (R) (B)

local notation "H" => actualStableCanonicalLogarithmicLine_arbitraryBase F
local notation "o" => IsLocalRing.closedPoint K
local notation "one" => WP.Geometry.SectionConormal.unit

theorem along_nonempty [IsNoetherian Y] [IsReduced Y] (s : Along F f d)
    (hs : s ≠ 0) : (away s : Set Y).Nonempty := by
  by_contra hh
  apply hs
  apply Subtype.ext
  funext i
  change s.val i = 0
  apply isNilpotent_iff_eq_zero.mp
  apply (Y.isNilpotent_iff_basicOpen_eq_bot_of_isCompact (NoetherianSpace.isCompact _) _).mpr
  rw [chart_eq (R) (B) s (along_unit F f)]
  exact bot_unique (fun x hx => (hh ⟨x,hx.1⟩).elim)

set_option maxHeartbeats 2000000 in
-- Pull back the exact finite frames along the chosen component morphism.
theorem section_with_zero [IsNoetherian Y] [IsReduced Y] (hr : 0 < r)
    {M : Y.Modules} (e : (Scheme.Modules.pullback f).obj H ≅ M)
    (y : pt K ⟶ Y) (t : one Y ⟶ M) (ht : t ≠ 0) (hz : (Scheme.Modules.pullback y).map t = 0) :
    ∃ s : Along F f r, (away s : Set Y).Nonempty ∧ y o ∉ away s := by
  have hs : ∃ z : Along F f 1, z ≠ 0 ∧ y o ∉ away z := by
    let E := actualRankOneFrame_pullback O (A).frame f e (A).covers
    have h : iSup (R) = ⊤ := f.iSup_preimage_eq_top (A).covers
    let u (i j : Fin (A).size) : Γ(Y,R i ⊓ R j) := actualOpenFrameTransition (R) E i j
    have he : u = B := actualRankOneFrame_pullback_transition O (A).frame f e (A).covers
    unfold Along
    rw [← he]
    exact ⟨actualFramedDegreeOneSection M (R) E h t,
      actualFramedDegreeOneSection_nonzero M (R) E h t ht,
      actualFramedDegreeOneSection_not_mem_nonvanishing_of_pullback_zero M (R) E h y t hz _⟩
  obtain ⟨z,hz',hy⟩ := hs
  obtain ⟨s,hs⟩ := along_power F f hr z
  refine ⟨s,?_,?_⟩
  · rw [hs]
    exact along_nonempty F f z hz'
  · rw [hs]
    exact hy

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
