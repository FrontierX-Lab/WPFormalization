import Papers.WP.Proof.AlgebraicGeometry.ActualClopenLinePowerSectionExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualLinePowerFiniteRationalInterpolation

/-! Finite rational interpolation away from a clopen component preserves
any prescribed section on that component at the same positive degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X Y : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    (f : Y ⟶ X) [IsOpenImmersion f] (hc : IsClosed (Set.range f))

private abbrev V (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev Grade (d : ℕ) := actualZariskiLinePowerSections O u d
private abbrev RestrictedGrade (d : ℕ) := actualZariskiLinePowerSections (fun i => f ⁻¹ᵁ O i)
  (actualZariskiGluedLine_restrictTransition O u f) d
private abbrev C := actualClopenComplement f hc

omit [IsOpenImmersion f] in
/-- Coincident pulled sections have equal values at rational points in the
range of the pullback scheme, in the same original frame. -/
theorem actualLinePowerRationalFrameEvaluation_eq_of_equal_pullbacks
    (hu : ∀ i j, IsUnit (u i j)) (p : Spec (CommRingCat.of K) ⟶ X)
    {i : ι} (hi : ⊤ ≤ p ⁻¹ᵁ V O i) (hp : p (IsLocalRing.closedPoint K) ∈ Set.range f)
    {d : ℕ} (s t : Grade O u d)
    (h : actualZariskiLinePowerSections_pullback O u f d s =
      actualZariskiLinePowerSections_pullback O u f d t) :
    actualLinePowerRationalFrameEvaluation O u p hi s =
      actualLinePowerRationalFrameEvaluation O u p hi t := by
  let P := actualZariskiLinePowerSections_pullback O u f d
  have hv : P (s - t) = 0 := by rw [map_sub, show P s = P t from h, sub_self]
  have hz : f ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing O u (s - t) = ⊥ := by
    rw [← actualZariskiLinePowerSections_nonvanishing_pullback, show P (s - t) = 0 from hv]
    unfold actualZariskiLinePowerSections_nonvanishing
    apply iSup_eq_bot.mpr
    intro j
    exact Y.basicOpen_zero ((⊤ : Y.Opens) ⊓ f ⁻¹ᵁ O j)
  have hNV : p (IsLocalRing.closedPoint K) ∉
      actualZariskiLinePowerSections_nonvanishing O u (s - t) := by
    obtain ⟨y, hy⟩ := hp
    intro hNV
    have hy' : y ∈ f ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing O u (s - t) := by
      change f y ∈ actualZariskiLinePowerSections_nonvanishing O u (s - t)
      rwa [hy]
    rw [hz] at hy'
    exact hy'
  have hEval := not_congr (actualLinePowerRationalFrameEvaluation_ne_zero_iff O u p hi hu (s - t))
  have h0 : actualLinePowerRationalFrameEvaluation O u p hi (s - t) = 0 :=
    not_not.mp (hEval.mpr hNV)
  change ((p.appLE (V O i) ⊤ hi ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom)
    ((s - t).val i) = 0 at h0
  change ((p.appLE (V O i) ⊤ hi ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom)
    (s.val i - t.val i) = 0 at h0
  rw [map_sub, sub_eq_zero] at h0
  exact h0

include hc
set_option maxHeartbeats 2600000 in
-- Both corrective sections are extended by zero from the original clopen component.
/-- The original rational point evaluations off a clopen component and
the restriction to that component can be prescribed simultaneously. -/
theorem exists_actualClopenLinePower_prescribedRationalInterpolation
    [IsAlgClosed K] [LocallyOfFiniteType q] [Finite ι]
    (hAffine : ∀ i, IsAffineOpen (V O i))
    (hOverlap : ∀ i j, IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)))
    (hu : ∀ i j, IsUnit (u i j))
    {J : Type} [Finite J] (p : J → (Spec (CommRingCat.of K) ⟶ X))
    (hp : ∀ j, p j ≫ q = 𝟙 _)
    (hinj : Function.Injective (fun j => p j (IsLocalRing.closedPoint K)))
    (i : J → ι) (hi : ∀ j, ⊤ ≤ (p j) ⁻¹ᵁ V O (i j))
    (hoff : ∀ j, p j (IsLocalRing.closedPoint K) ∉ Set.range f)
    (hLocal : ∀ j, ∃ (d : ℕ) (_ : 0 < d) (s : Grade O u d),
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O u s) ∧
        p j (IsLocalRing.closedPoint K) ∈ actualZariskiLinePowerSections_nonvanishing O u s) :
    ∃ (d : ℕ) (_ : 0 < d), ∀ (b : RestrictedGrade O u f d) (v : J → K),
      ∃ s : Grade O u d, actualZariskiLinePowerSections_pullback O u f d s = b ∧
        ∀ j, actualLinePowerRationalFrameEvaluation O u (p j) (hi j) s = v j := by
  obtain ⟨d, hd, H⟩ := exists_actualLinePowerSection_simultaneousRationalInterpolation
    q O u hAffine hOverlap hu p hp hinj i hi hLocal
  refine ⟨d, hd, fun b v => ?_⟩
  obtain ⟨s, hs⟩ := H v
  let P := actualZariskiLinePowerSections_pullback O u f d
  obtain ⟨a, ha, h₀a⟩ := actualClopenLinePowerSection_exists_extension f hc O u (P s)
  obtain ⟨c, hcc, h₀c⟩ := actualClopenLinePowerSection_exists_extension f hc O u b
  have hZero (t : Grade O u d)
      (h₀ : ∀ k, openCoefficientRestriction (inf_le_right : C f hc ⊓ V O k ≤ V O k)
        (t.val k) = 0) (j : J) : actualLinePowerRationalFrameEvaluation O u (p j) (hi j) t = 0 := by
    by_contra h
    have ht := (actualLinePowerRationalFrameEvaluation_ne_zero_iff O u (p j) (hi j) hu t).mp h
    rw [actualClopenLinePowerSection_extension_nonvanishing f hc O u (P t) t rfl h₀] at ht
    obtain ⟨z, _, hz⟩ := ht
    exact hoff j ⟨z, hz⟩
  refine ⟨s - a + c, ?_, fun j => ?_⟩
  · change P (s - a + c) = b
    rw [map_add, map_sub, show P a = P s from ha, show P c = b from hcc, sub_self, zero_add]
  · let L := actualLinePowerRationalFrameEvaluationLinear O u (p j) (hi j) q (hp j) d
    change L (s - a + c) = v j
    have ha' : L a = 0 := hZero a h₀a j
    have hc' : L c = 0 := hZero c h₀c j
    have hs' : L s = v j := hs j
    rw [map_add, map_sub, ha', hc', sub_zero, add_zero, hs']

end WP.AlgebraicGeometry.MarkedCurves
