import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableClosedLift
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableClosedSeparation
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneAffinePositiveBasis

/-! Stability over a local ring carrying a finite projection to the relative line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog

open WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

open ValuedPower PositiveTest
variable {R : Type} [CommRing R] [IsLocalRing R] {g n : ℕ}
    (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)
    (A : LogarithmicFiniteFrames F)

local notation "O" => opens F A
local notation "Q" => F.projection
local notation "u" => frameCoeff (O) A.frame
local notation "k" => IsLocalRing.ResidueField R
local notation "r" => Spec.algebraMap R (k)
local notation "v" => pullback.fst (Q) (r)

local notation "P" => pullback.snd (Q) (r)
local notation "Y" => pullback (Q) (r)
local notation "W" => actualZariskiLinePowerSections_nonvanishing (O) (u)
local notation "z" => IsLocalRing.closedPoint R

include F in
private theorem closed_point (x : F.curve) (hx : (Q) x = (z)) : ∃ y : ↥(Y), (v) y = x := by
  have h : (r) (IsLocalRing.closedPoint (k)) = (z) :=
    IsLocalRing.comap_closedPoint (IsLocalRing.residue R)
  obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback (Q) (r)) x (IsLocalRing.closedPoint (k)) (hx.trans h.symm)
  exact ⟨y, hy⟩

private theorem closed_cover (h : ∀ x : ↥(Y),
    ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections (O) (u) d), (v) x ∈ (W) s) :
    actualZariskiLineSectionProj_hasPositiveCover (O) (u) := by
  let J := {t : Σ d : ℕ, actualZariskiLinePowerSections (O) (u) d // 0 < t.1}
  let V (j : J) := (W) j.val.2
  let _ : IsProper (Q) := F.proper
  have H : Set.range ((Q).fiberι (z)) ⊆ (iSup V : F.curve.Opens) := by
    rw [Scheme.Hom.range_fiberι]
    intro x hx
    obtain ⟨y, rfl⟩ := closed_point F x hx
    obtain ⟨d, hd, s, hs⟩ := h y
    exact Opens.mem_iSup.mpr ⟨⟨⟨d, s⟩, hd⟩, hs⟩
  obtain ⟨U, hz, hU⟩ := actualProper_residueFibre_open_neighbourhood (Q) (z) _ H
  rw [IsLocalRing.closed_point_mem_iff.mp hz, Scheme.Hom.preimage_top] at hU
  intro x
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hU (show x ∈ (⊤ : F.curve.Opens) from trivial))
  exact ⟨j.val.1, j.property, j.val.2, Opens.mem_iSup.mp hj⟩

set_option maxHeartbeats 1600000 in
-- Keep the actual restriction map and its source in the separation calculation.
theorem positive_of_lift [Algebra ℂ R] (hc : ClosedStable F) (hr : 2 < 2 * g + n)
    (m : ℕ) (hm : ∀ d : ℕ, m ≤ d → Function.Surjective
      (actualZariskiLinePowerSections_pullback (O) (u) (v) d)) : Positive (O) A.frame := by
  let _ : IsProper (Q) := F.proper
  let _ : IsProper (P) := inferInstanceAs (IsProper (pullback.snd _ _))
  let _ : IsAffineHom (v) := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (Q) (r)).flip (inferInstanceAs (IsAffineHom (r)))
  let _ : (Y).IsSeparated := ⟨by rw [← terminal.comp_from (P)]; infer_instance⟩
  let V := fun i => (v) ⁻¹ᵁ (O) i
  let c := actualZariskiGluedLine_restrictTransition (O) (u) (v)
  have ha (i) : IsAffineOpen (V i) := (A.opens i).property.preimage (v)
  have hb (i) : IsAffineOpen (⊤ ⊓ V i) := by rw [top_inf_eq]; exact ha i
  have hab (i j) : IsAffineOpen (⊤ ⊓ (V i ⊓ V j)) := by
    rw [top_inf_eq]
    exact (ha i).inf (ha j)
  have hu (i j) : IsUnit ((u) i j) := (actualOpenFrameTransition (O) A.frame i j).isUnit
  have hv (i j) : IsUnit (c i j) := (hu i j).map ((v).app ((O) i ⊓ (O) j)).hom
  have hp := closed_positive F A hc hr
  apply affine_of_closed_separation (O) (u) (Q) hu
  · apply closed_cover F A
    intro x
    obtain ⟨d, hd, hmd, s, hs, -⟩ :=
      actualZariskiLinePowerSections_basis_of_affinePositiveSubcover V c hb hab hv (P) hp m
        (show x ∈ (⊤ : (Y).Opens) from trivial)
    obtain ⟨t, rfl⟩ := hm d hmd s
    rw [actualZariskiLinePowerSections_nonvanishing_pullback] at hs
    exact ⟨d, hd, t, hs⟩
  · intro x y hx hy hn
    obtain ⟨x', rfl⟩ := closed_point F x hx
    obtain ⟨y', rfl⟩ := closed_point F y (hy.trans hx)
    obtain ⟨d, hd, hmd, s, hs⟩ :=
      actualZariskiLinePowerSections_separates_of_affinePositiveSubcover V c hb hab hv (P) hp m
        (show x' ≠ y' from fun e => hn (congrArg (v) e))
    obtain ⟨t, rfl⟩ := hm d hmd s
    rw [actualZariskiLinePowerSections_nonvanishing_pullback] at hs
    exact ⟨d, hd, t, hs⟩

theorem stable_finite_line [Algebra ℂ R] (hc : ClosedStable F) (hr : 2 < 2 * g + n)
    {ρ : Polynomial ℚ →+* R} (f : F.curve ⟶ Line ℚ R ρ) [IsFinite f]
    (hf : f ≫ toBase ℚ R ρ = (Q)) : HasFiniteGeometricAutomorphisms F := by
  let _ : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  let B := logarithmicFiniteFrames F
  obtain ⟨m, hm⟩ := closed_lift F B hc hr f hf
  exact stable_of_positive F hr (opens F B) B.frame B.covers (positive_of_lift F B hc hr m hm)

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
