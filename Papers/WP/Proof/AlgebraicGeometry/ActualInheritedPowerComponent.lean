import Papers.WP.Proof.AlgebraicGeometry.ActualFramedPowerOverlapValue
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingInheritedReframe

/-! Literal degree and coefficients in the inherited frame algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedPower

variable {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules} {ι κ : Type} {d : ℕ}

abbrev component {O : ι → X.Opens} {u : ∀ i j, Γ(X, O i ⊓ O j)}
    (x : actualZariskiLinePowerSections O u d) : actualZariskiLineSectionRing O u :=
  DirectSum.of (actualZariskiLinePowerSections O u) d x

private theorem cast_component {O : ι → X.Opens} {u v : ∀ i j, Γ(X, O i ⊓ O j)}
    (h : u = v) (x : actualZariskiLinePowerSections O u d) :
    ∃ y : actualZariskiLinePowerSections O v d,
      actualZariskiLineSectionRing_congrTransition h (component x) = component y ∧
      ∀ i, y.val i = x.val i := by
  subst v
  exact ⟨x, rfl, fun _ => rfl⟩

variable (O : ι → X.Opens) (I : Atlas M O)
    (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ N)
    (hO : iSup O = ⊤)

abbrev inverseChart (i : ι) := f ⁻¹ᵁ O i

theorem inverseCover (h : iSup O = ⊤) : iSup (inverseChart O f) = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show f y ∈ iSup O from h ▸ Opens.mem_top _)
  exact Opens.mem_iSup.mpr ⟨i,hi⟩

abbrev inherited := actualRankOneFrame_pullback O I f b hO

theorem inherit_component (x : actualZariskiLinePowerSections O (frameCoeff O I) d) :
    ∃ y : actualZariskiLinePowerSections (inverseChart O f)
      (frameCoeff (inverseChart O f) (inherited O I f b hO)) d,
      actualRankOneSectionRing_pullbackInFrames O I f b hO (component x) = component y ∧
      ∀ i, y.val i = f.app (⊤ ⊓ O i) (x.val i) := by
  let k := (actualRankOneFrame_pullback_transition O I f b hO).symm
  let z := actualZariskiLinePowerSections_pullback O (frameCoeff O I) f d x
  obtain ⟨y,hy,he⟩ := cast_component k z
  refine ⟨y, ?_, he⟩
  change actualZariskiLineSectionRing_congrTransition k
    (actualZariskiLineSectionRing_pullback O (frameCoeff O I) f
      (DirectSum.of (actualZariskiLinePowerSections O (frameCoeff O I)) d x)) = _
  rw [actualZariskiLineSectionRing_pullback_of]
  exact hy

end WP.AlgebraicGeometry.MarkedCurves.ValuedPower
