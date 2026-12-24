import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneZeroIdeal

/-! Test the scheme-theoretic vanishing of the section on every actual
pullback. This is insensitive to the choice of frames on the test scheme. -/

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
variable {d : ℕ} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    (t : actualZariskiLinePowerSections O u d)

theorem pull_zero (f : Y ⟶ X) :
    actualZariskiLineSectionRing_pullback O u f
      (DirectSum.of (actualZariskiLinePowerSections O u) d t) = 0 ↔
      ∀ i, f.app (W O i) (t.val i) = 0 := by
  rw [actualZariskiLineSectionRing_pullback_of]
  let P := fun i => f ⁻¹ᵁ O i
  let v := actualZariskiGluedLine_restrictTransition O u f
  have he : Function.Injective (DirectSum.of (actualZariskiLinePowerSections P v) d) :=
    DirectSum.of_injective d
  constructor
  · intro h
    have h₀ : actualZariskiLinePowerSections_pullback O u f d t = 0 :=
      he (h.trans (map_zero _).symm)
    intro i
    exact congrArg (fun a : actualZariskiLinePowerSections P v d => a.val i) h₀
  · intro h
    have h₀ : actualZariskiLinePowerSections_pullback O u f d t = 0 :=
      Subtype.ext (funext h)
    rw [h₀,map_zero]

variable {M : X.Modules} {N : Y.Modules} {κ : Type}
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (P : κ → Y.Opens)
    (G : ∀ i, N.over (P i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (P i)))
    (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ N)
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)

abbrev frameUnit (i j) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j

local notation "c" => frameUnit O F

theorem pull_frames_zero (t : actualZariskiLinePowerSections O c d) :
    actualRankOneSectionRing_pullbackToFrames O F f b hO P G hP
      (DirectSum.of (actualZariskiLinePowerSections O c) d t) = 0 ↔
      ∀ i, f.app (W O i) (t.val i) = 0 := by
  rw [actualRankOneSectionRing_pullbackToFrames_eq_reframePullback, RingHom.comp_apply,
    ← pull_zero O c t f]
  exact map_eq_zero_iff _
    (actualRankOneSectionRing_reframePullback O F P G f b hO hP).injective

theorem zero_test [Finite ι] [∀ i, IsAffineHom (W O i).ι] [QuasiCompact f]
    (t : actualZariskiLinePowerSections O c d) (hA : ∀ i, IsAffineOpen (W O i)) :
    zeroIdeal O c t hA ≤ f.ker ↔
      actualRankOneSectionRing_pullbackToFrames O F f b hO P G hP
        (DirectSum.of (actualZariskiLinePowerSections O c) d t) = 0 := by
  rw [zero_le O c t hA hO f, pull_frames_zero]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
