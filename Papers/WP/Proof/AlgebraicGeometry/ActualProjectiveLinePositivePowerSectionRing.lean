import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLinePositivePowerAffineCover
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjNonvanishing

/-! The positive sections are the actual homogeneous grades of the
original projective-line transition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace LaurentPolynomial
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.ProjectiveH1

variable (K : Type) [Field K]

private abbrev X := projectiveLine K
private abbrev O (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev W := (lineOverlap K).opensRange
private abbrev u := linePositivePowerTransitionFamily K 1

/-- The actual Laurent transition of a nonnegative degree is the corresponding
power of the original positive degree-one transition. -/
theorem linePositivePowerTransition_pow (d : ℕ) :
    linePositivePowerTransition K d = linePositivePowerTransition K 1 ^ d := by
  unfold linePositivePowerTransition
  rw [← map_pow, T_pow]
  norm_num

/-- The original two affine trivializations have the transition of the actual
homogeneous degree. -/
theorem linePositivePowerTransitionFamily_pow (d : ℕ) :
    linePositivePowerTransitionFamily K d = fun i j => u K i j ^ d := by
  let t₁ := (linePositivePowerTransition_isUnit K 1).unit
  let tₙ := (linePositivePowerTransition_isUnit K d).unit
  have h : tₙ = t₁ ^ d := by
    apply Units.ext
    change (↑tₙ : Γ(X K, W K)) = (↑t₁ : Γ(X K, W K)) ^ d
    rw [(linePositivePowerTransition_isUnit K d).unit_spec,
      (linePositivePowerTransition_isUnit K 1).unit_spec]
    exact linePositivePowerTransition_pow K d
  have ht : (↑tₙ : Γ(X K, W K)) = (↑t₁ : Γ(X K, W K)) ^ d := by
    rw [h, Units.val_pow_eq_pow_val]
  have hi : (↑tₙ⁻¹ : Γ(X K, W K)) = (↑t₁⁻¹ : Γ(X K, W K)) ^ d := by
    rw [h, ← inv_pow, Units.val_pow_eq_pow_val]
  funext i j
  cases i <;> cases j
  · exact (one_pow d).symm
  · let hle : O K false ⊓ O K true ≤ W K := (lineOverlap_range K).ge
    let r := ((X K).presheaf.map (homOfLE hle).op).hom
    change r (↑tₙ⁻¹) = r (↑t₁⁻¹) ^ d
    rw [← map_pow, hi]
  · let hle : O K true ⊓ O K false ≤ W K := by
      rw [inf_comm, ← lineOverlap_range K]
    let r := ((X K).presheaf.map (homOfLE hle).op).hom
    change r (↑tₙ) = r (↑t₁) ^ d
    rw [← map_pow, ht]
  · exact (one_pow d).symm

private abbrev Family := ∀ i j : Bool, Γ(X K, O K i ⊓ O K j)

private abbrev GluedSection (v : Family K) :=
  Γ(actualZariskiGluedLine (O K) v, (⊤ : (X K).Opens))

private def gluedSectionCongr {v w : Family K} (h : v = w) :
    GluedSection K v ≃+ GluedSection K w := h ▸ AddEquiv.refl _

private def windowNonvanishing (v : Family K) (s : GluedSection K v) : (X K).Opens :=
  ⨆ i, (X K).basicOpen (s.val i)

private theorem windowNonvanishing_congr {v w : Family K} (h : v = w)
    (s : GluedSection K v) :
    windowNonvanishing K w (gluedSectionCongr K h s) = windowNonvanishing K v s := by
  subst w
  rfl

/-- The homogeneous section space is precisely the genuine global section
space of the original line with its actual Laurent transition. -/
def actualProjectiveLinePositivePower_homogeneousSections (d : ℕ) :
    Γ(actualProjectiveLinePositivePower K d, (⊤ : (X K).Opens)) ≃+
      actualZariskiLinePowerSections (O K) (u K) d :=
  gluedSectionCongr K (linePositivePowerTransitionFamily_pow K d)

private abbrev res {U V : (X K).Opens} (h : V ≤ U) : Γ(X K, U) →+* Γ(X K, V) :=
  ((X K).presheaf.map (homOfLE h).op).hom

private theorem res_trans {U V A : (X K).Opens} (h : V ≤ U) (j : A ≤ V) (s : Γ(X K, U)) :
    res K j (res K h s) = res K (j.trans h) s := by
  change (X K).presheaf.map (homOfLE j).op ((X K).presheaf.map (homOfLE h).op s) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem windowNonvanishing_eq (d : ℕ) (s : GluedSection K
    (linePositivePowerTransitionFamily K d)) :
    windowNonvanishing K _ s = actualProjectiveLinePositivePower_nonvanishing K s := by
  unfold windowNonvanishing actualProjectiveLinePositivePower_nonvanishing
  congr 1
  funext i
  let j : O K i ≤ (⊤ : (X K).Opens) ⊓ O K i := le_inf le_top le_rfl
  have h : (X K).basicOpen
      (res K (le_inf le_rfl le_rfl)
        (res K (inf_le_inf_right (O K i) (le_top : O K i ≤ ⊤)) (s.val i))) =
      (X K).basicOpen (s.val i) := by
    rw [res_trans]
    change (X K).basicOpen ((X K).presheaf.map (homOfLE j).op (s.val i)) = _
    rw [Scheme.basicOpen_res, inf_eq_right.mpr]
    exact ((X K).basicOpen_le (s.val i)).trans inf_le_right
  exact h.symm

/-- The original nonvanishing loci are unchanged when the global sections
are read as the homogeneous grades of the actual section ring. -/
theorem actualProjectiveLinePositivePower_homogeneousSections_nonvanishing {d : ℕ}
    (s : Γ(actualProjectiveLinePositivePower K d, (⊤ : (X K).Opens))) :
    actualZariskiLinePowerSections_nonvanishing (O K) (u K)
      (actualProjectiveLinePositivePower_homogeneousSections K d s) =
        actualProjectiveLinePositivePower_nonvanishing K s :=
  (windowNonvanishing_congr K (linePositivePowerTransitionFamily_pow K d) s).trans
    (windowNonvanishing_eq K d s)

/-- The actual homogeneous section ring has an affine positive
nonvanishing cover at every strictly positive degree. -/
theorem actualProjectiveLinePositivePowerSectionRing_hasAffinePositiveCover {d : ℕ}
    (hd : 0 < d) (x : X K) :
    ∃ t : actualZariskiLinePowerSections (O K) (u K) d,
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing (O K) (u K) t) ∧
        x ∈ actualZariskiLinePowerSections_nonvanishing (O K) (u K) t := by
  obtain ⟨s,hs,hx⟩ := actualProjectiveLinePositivePower_hasAffinePositiveCover K hd x
  refine ⟨actualProjectiveLinePositivePower_homogeneousSections K d s, ?_⟩
  rw [actualProjectiveLinePositivePower_homogeneousSections_nonvanishing]
  exact ⟨hs,hx⟩

end WP.AlgebraicGeometry.ProjectiveH1
