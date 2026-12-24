import Papers.WP.Proof.AlgebraicGeometry.ActualLinePowerRationalFrameEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualLinePositiveSectionFiniteSupportInterpolation

/-! Finite residue values of actual original framed power sections can
be simultaneously prescribed in one positive degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.GroundSections
open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
  {ι : Type} [Finite ι] (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev Grade (d : ℕ) := actualZariskiLinePowerSections O u d
private abbrev NV {d : ℕ} := actualZariskiLinePowerSections_nonvanishing O u (d := d)

omit [IsAlgClosed K] [Finite ι] in
private theorem evaluation_cast {a b : ℕ} (h : a = b) {i : ι}
    (p : Spec (CommRingCat.of K) ⟶ X)
    (hp : ⊤ ≤ p ⁻¹ᵁ ((⊤ : X.Opens) ⊓ O i)) (s : Grade O u a) :
    actualLinePowerRationalFrameEvaluation O u p hp (h ▸ s : Grade O u b) =
      actualLinePowerRationalFrameEvaluation O u p hp s := by
  subst b
  rfl

set_option maxHeartbeats 3800000 in
-- Construct genuine sections supported at only one member of the finite family, align their powers,
-- and sum their exact ground-linear evaluations.
/-- If every member of a finite family of different original rational
points has a genuine affine positive nonvanishing neighbourhood, all
prescribed residues in the specified original frames are attained by
actual global sections of one common positive power. -/
theorem exists_actualLinePowerSection_simultaneousRationalInterpolation
    (hAffine : ∀ i, IsAffineOpen ((⊤ : X.Opens) ⊓ O i))
    (hOverlap : ∀ i j, IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)))
    (hu : ∀ i j, IsUnit (u i j))
    {J : Type} [Finite J] (p : J → (Spec (CommRingCat.of K) ⟶ X))
    (hp : ∀ j, p j ≫ q = 𝟙 _)
    (hinj : Function.Injective (fun j => p j (IsLocalRing.closedPoint K)))
    (i : J → ι) (hi : ∀ j, ⊤ ≤ (p j) ⁻¹ᵁ ((⊤ : X.Opens) ⊓ O (i j)))
    (hLocal : ∀ j, ∃ (d : ℕ) (_ : 0 < d) (s : Grade O u d),
      IsAffineOpen (NV O u s) ∧ p j (IsLocalRing.closedPoint K) ∈ NV O u s) :
    ∃ (e : ℕ) (_ : 0 < e), ∀ v : J → K, ∃ s : Grade O u e,
      ∀ j, actualLinePowerRationalFrameEvaluation O u (p j) (hi j) s = v j := by
  classical
  let x (j : J) := p j (IsLocalRing.closedPoint K)
  have hClosed (j : J) : IsClosed ({x j} : Set X) := by
    let _ : IsClosedImmersion (p j) := isClosedImmersion_of_comp_eq_id q (p j) (hp j)
    have hRange : Set.range (p j) = {x j} := by
      rw [Set.range_eq_singleton]
      intro z
      rw [show z = IsLocalRing.closedPoint K from Subsingleton.elim _ _]
    rw [← hRange]
    exact (p j).isClosedEmbedding.isClosed_range
  have hBasis (j : J) : ∃ (e : ℕ) (_ : 0 < e) (s : Grade O u e),
      ∀ k, x k ∈ NV O u s ↔ k = j := by
    obtain ⟨d, hd, t, ht, hPoint⟩ := hLocal j
    let w (k : J) : K := if k = j then 1 else 0
    have hw (k : J) : w k ≠ 0 ↔ k = j := by
      by_cases h : k = j <;> simp [w, h]
    have hPlace (k : J) (h : w k ≠ 0) : x k ∈ NV O u t := (hw k).mp h ▸ hPoint
    obtain ⟨e, he, s, _, hs⟩ := exists_actualLinePowerSection_finitePoint_nonvanishingPattern
      q O u hAffine hOverlap hu hd t ht x hinj hClosed w hPlace
    exact ⟨e, he, s, fun k => (hs k).trans (hw k)⟩
  choose d hd s hs using hBasis
  let _ : Fintype J := Fintype.ofFinite J
  let e := ∏ j, d j
  have he : 0 < e := Finset.prod_pos (fun j _ => hd j)
  have hDiv (j : J) : d j ∣ e := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  choose m hm using hDiv
  have hmPos (j : J) : 0 < m j := by
    by_contra h
    have hz := Nat.eq_zero_of_not_pos h
    have hh := hm j
    rw [hz, mul_zero] at hh
    exact he.ne' hh
  let t (j : J) : Grade O u e := (hm j).symm ▸ actualZariskiLineSection_power O u (m j) (s j)
  let z (k : J) (a : ℕ) (s : Grade O u a) :=
    actualLinePowerRationalFrameEvaluation O u (p k) (hi k) s
  have hVal (j k : J) : z k e (t j) = (z k (d j) (s j)) ^ m j := by
    exact (evaluation_cast O u (hm j).symm (p k) (hi k) _).trans
      (actualLinePowerRationalFrameEvaluation_power O u (p k) (hi k) (s j) (m j))
  have hz (j k : J) : z k e (t j) ≠ 0 ↔ k = j := by
    rw [hVal]
    constructor
    · intro h
      have h' : z k (d j) (s j) ≠ 0 := by
        intro h0
        apply h
        rw [h0, zero_pow (hmPos j).ne']
      exact (hs j k).mp ((actualLinePowerRationalFrameEvaluation_ne_zero_iff
        O u (p k) (hi k) hu _).mp h')
    · intro h
      exact pow_ne_zero _ ((actualLinePowerRationalFrameEvaluation_ne_zero_iff
        O u (p k) (hi k) hu _).mpr ((hs j k).mpr h))
  let _ : Module K (Grade O u e) := Module.compHom _ (constants q).hom
  let E (k : J) := actualLinePowerRationalFrameEvaluationLinear O u (p k) (hi k) q (hp k) e
  let b (j : J) := (z j e (t j))⁻¹ • t j
  have hE (j k : J) : E k (b j) = if j = k then 1 else 0 := by
    change E k ((z j e (t j))⁻¹ • t j) = _
    rw [map_smul]
    change (z j e (t j))⁻¹ * z k e (t j) = _
    by_cases h : j = k
    · subst k
      simpa only [ite_true] using inv_mul_cancel₀ ((hz j j).mpr rfl)
    · have h0 : z k e (t j) = 0 := by
        by_contra h'
        exact h ((hz j k).mp h').symm
      simp [h, h0]
  refine ⟨e, he, fun v => ⟨∑ j, v j • b j, fun k => ?_⟩⟩
  change E k (∑ j, v j • b j) = v k
  rw [map_sum]
  simp [map_smul, hE]

end WP.AlgebraicGeometry.MarkedCurves
