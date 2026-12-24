import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalLineSectionFrameNonvanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionPoleCancellation
import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections

/-! Field-valued evaluations of the literal original line power
coefficients in a prescribed original frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j)) {i : ι}
  (p : Spec (CommRingCat.of K) ⟶ X)
  (hi : ⊤ ≤ p ⁻¹ᵁ ((⊤ : X.Opens) ⊓ O i))

private abbrev W (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev point := p (IsLocalRing.closedPoint K)
private abbrev r := p.appLE (W O i) ⊤ hi ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom

/-- The actual evaluation of an original framed power is the
field-valued evaluation of its literal coefficient on that frame. -/
def actualLinePowerRationalFrameEvaluation {d : ℕ}
    (s : actualZariskiLinePowerSections O u d) : K :=
  r O p hi (s.val i)

include hi in
private theorem actualPointCoeff_mem_frame : point p ∈ W O i :=
  hi (Opens.mem_top (IsLocalRing.closedPoint K))

/-- A section is nonvanishing at this original rational point
exactly when its actual evaluation in its chosen frame is nonzero. -/
theorem actualLinePowerRationalFrameEvaluation_ne_zero_iff
    (hu : ∀ i j, IsUnit (u i j)) {d : ℕ} (s : actualZariskiLinePowerSections O u d) :
    actualLinePowerRationalFrameEvaluation O u p hi s ≠ 0 ↔
      point p ∈ actualZariskiLinePowerSections_nonvanishing O u s := by
  let c := s.val i
  let B := Spec (CommRingCat.of K)
  let ρ := p.appLE (W O i) ⊤ hi
  let D (j : ι) := actualZariskiLinePowerSections_chartOpen O u s j
  have hChart : point p ∈ actualZariskiLinePowerSections_nonvanishing O u s ↔ point p ∈ D i := by
    constructor
    · intro h
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp h
      have hi₀ := actualPointCoeff_mem_frame O p hi
      have hj₀ : point p ∈ W O j := X.basicOpen_le (f := s.val j) hj
      let J := (⊤ : X.Opens) ⊓ (O i ⊓ O j)
      have hl : point p ∈ J ⊓ D j := ⟨⟨hi₀.1, hi₀.2, hj₀.2⟩, hj⟩
      rw [← actualZariskiLinePowerSections_chartOpen_overlap O u s i j (hu i j)] at hl
      exact hl.2
    · intro h
      exact le_iSup D i h
  rw [hChart]
  have hB : B.basicOpen (ρ c) = p ⁻¹ᵁ D i := by
    change B.basicOpen (p.appLE (W O i) ⊤ hi c) = p ⁻¹ᵁ X.basicOpen c
    rw [Scheme.basicOpen_appLE, top_inf_eq]
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom (ρ c) ≠ 0 ↔
    IsLocalRing.closedPoint K ∈ p ⁻¹ᵁ D i
  rw [← hB]
  constructor
  · intro h
    have hUnit : IsUnit ((Scheme.ΓSpecIso (CommRingCat.of K)).hom (ρ c)) :=
      isUnit_iff_ne_zero.mpr h
    have hρ : IsUnit (ρ c) := by
      have h' := hUnit.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
      change IsUnit ((Scheme.ΓSpecIso (CommRingCat.of K)).inv
        ((Scheme.ΓSpecIso (CommRingCat.of K)).hom (ρ c))) at h'
      rwa [Iso.hom_inv_id_apply] at h'
    rw [B.basicOpen_of_isUnit hρ]
    exact Opens.mem_top _
  · intro h hre
    have hρ : ρ c = 0 :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).hom).injective
        (hre.trans (map_zero _).symm)
    rw [hρ, B.basicOpen_zero] at h
    exact h

private theorem evaluation_ground (q : X ⟶ Spec (CommRingCat.of K)) (hp : p ≫ q = 𝟙 _)
    (k : K) :
    r O p hi (openCoefficientRestriction (le_top : W O i ≤ ⊤) (constants q k)) = k := by
  let e := Scheme.ΓSpecIso (CommRingCat.of K)
  have h : constants q ≫ X.presheaf.map (homOfLE (le_top : W O i ≤ ⊤)).op ≫ r O p hi = 𝟙 _ := by
    change e.inv ≫ q.appLE ⊤ (W O i) (show W O i ≤ q ⁻¹ᵁ ⊤ from le_top) ≫
      p.appLE (W O i) ⊤ hi ≫ e.hom = _
    rw [← Category.assoc (q.appLE _ _ _) (p.appLE _ _ _) e.hom,
      Scheme.Hom.appLE_comp_appLE, hp]
    have hId : Scheme.Hom.appLE (𝟙 (Spec (CommRingCat.of K))) ⊤ ⊤ (by simp) = 𝟙 _ := by
      unfold Scheme.Hom.appLE
      rw [Scheme.Hom.id_app, Category.id_comp]
      exact (Spec (CommRingCat.of K)).presheaf.map_id (op ⊤)
    rw [hId, Category.id_comp, Iso.inv_hom_id]
  exact ConcreteCategory.congr_hom h k

/-- Exact interpolation on the original field is linear in the
original ground action and uses the actual chosen original frame. -/
def actualLinePowerRationalFrameEvaluationLinear (q : X ⟶ Spec (CommRingCat.of K))
    (hp : p ≫ q = 𝟙 _) (d : ℕ) :
    letI := Module.compHom (actualZariskiLinePowerSections O u d) (constants q).hom
    actualZariskiLinePowerSections O u d →ₗ[K] K := by
  let _ : Module K (actualZariskiLinePowerSections O u d) :=
    Module.compHom _ (constants q).hom
  refine
    { toFun := actualLinePowerRationalFrameEvaluation O u p hi
      map_add' := fun s t => map_add (r O p hi).hom _ _
      map_smul' := ?_ }
  intro k s
  change r O p hi (openCoefficientRestriction (le_top : W O i ≤ ⊤) (constants q k) *
    s.val i) = k * r O p hi (s.val i)
  rw [map_mul, evaluation_ground O p hi q hp]

/-- Actual evaluation commutes with powers of the original section. -/
theorem actualLinePowerRationalFrameEvaluation_power {d : ℕ}
    (s : actualZariskiLinePowerSections O u d) (n : ℕ) :
    actualLinePowerRationalFrameEvaluation O u p hi (actualZariskiLineSection_power O u n s) =
      (actualLinePowerRationalFrameEvaluation O u p hi s) ^ n :=
  map_pow (r O p hi).hom _ _

end WP.AlgebraicGeometry.MarkedCurves
