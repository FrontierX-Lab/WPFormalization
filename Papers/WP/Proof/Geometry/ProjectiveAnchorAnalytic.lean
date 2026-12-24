import Papers.WP.Proof.Geometry.ProjectiveConfigurationForget
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! Analytic cross-ratios for arbitrary four labels of the actual normalized
configuration. A fixed pole avoiding the four points at a base point gives
ordinary affine analytic coordinates in a neighborhood of that point. -/

noncomputable section
namespace WP.Geometry.ProjectiveConfiguration

open Matrix OnePoint Filter Set Topology
open scoped Manifold ContDiff Topology

variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ}

def canonicalRepresentative (q : OrbitQuotient K n) : Configuration K n :=
  canonical (quotientCoordinates q)

@[simp] theorem projection_canonicalRepresentative (q : OrbitQuotient K n) :
    projection (canonicalRepresentative q) = q := quotientEquivParameter.left_inv q

def selectedQuadruple (a : Fin 4 ↪ Fin (3 + n)) (q : OrbitQuotient K n) :
    ProjectiveQuadruple.Configuration K := a.trans (canonicalRepresentative q)

theorem continuous_canonicalRepresentative :
    Continuous (canonicalRepresentative (K := ℂ) (n := n)) :=
  continuous_canonical.comp continuous_quotientCoordinates

theorem continuous_selectedQuadruple_eval (a : Fin 4 ↪ Fin (3 + n)) (i : Fin 4) :
    Continuous (fun q : OrbitQuotient ℂ n => selectedQuadruple a q i) :=
  (continuous_eval (a i)).comp continuous_canonicalRepresentative

/-- Affine value after applying the actual Möbius transformation with pole at `a`. -/
def poleAffine (a : ℂ) (x : OnePoint ℂ) : ℂ := x.elim 0 (fun z => (z - a)⁻¹)

theorem coe_poleAffine (a : ℂ) (x : OnePoint ℂ) (hx : x ≠ (a : OnePoint ℂ)) :
    ((poleAffine a x : ℂ) : OnePoint ℂ) = OnePointMobiusTopology.poleMatrix a • x := by
  cases x with
  | infty =>
    simp [poleAffine, OnePointMobiusTopology.poleMatrix, OnePoint.smul_infty_eq_ite]
  | coe z =>
    have hz : z - a ≠ 0 := sub_ne_zero.mpr (by simpa using hx)
    simp [poleAffine, OnePointMobiusTopology.poleMatrix, OnePoint.smul_some_eq_ite,
      ← sub_eq_add_neg, hz, one_div]

theorem analyticAt_pole_canonical (a : ℂ) (q₀ : OrbitQuotient ℂ n) (j : Fin (3 + n))
    (ha : canonicalRepresentative q₀ j ≠ (a : OnePoint ℂ)) :
    ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ω
      (fun q : OrbitQuotient ℂ n => poleAffine a (canonicalRepresentative q j)) q₀ := by
  revert ha
  refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) j
  · fin_cases i <;>
      change ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ω (fun _ : OrbitQuotient ℂ n => _) q₀ <;>
      exact contMDiffAt_const
  · have hc : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ω
        (fun q : OrbitQuotient ℂ n => complexCoordinates n q i) :=
      (contDiff_apply ℂ ℂ i).contMDiff.comp (complexCoordinates_analytic n)
    have hne : complexCoordinates n q₀ i - a ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      apply hi
      simp only [canonicalRepresentative, canonical_tail]
      exact congrArg (fun z : ℂ => (z : OnePoint ℂ)) he
    simp only [canonicalRepresentative, canonical_tail, poleAffine, OnePoint.elim_some]
    change ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ω
      (fun q : OrbitQuotient ℂ n => (complexCoordinates n q i - a)⁻¹) q₀
    exact ((hc q₀).sub contMDiffAt_const).inv₀ hne

/-- Every choice of four distinct labels gives an analytic cross-ratio on the
already constructed actual quotient manifold, including all positions of infinity. -/
theorem selected_crossRatio_analytic (a : Fin 4 ↪ Fin (3 + n)) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ω
      (fun q : OrbitQuotient ℂ n => ProjectiveQuadruple.crossRatioValue (selectedQuadruple a q)) := by
  intro q₀
  obtain ⟨b, hb⟩ := ProjectiveQuadruple.exists_avoiding_pole (selectedQuadruple a q₀)
  let g := ProjGenLinGroup.mk (OnePointMobiusTopology.poleMatrix b)
  let c : OrbitQuotient ℂ n → Fin 4 → ℂ := fun q i => poleAffine b (selectedQuadruple a q i)
  have hc (i : Fin 4) : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ω (fun q => c q i) q₀ :=
    analyticAt_pole_canonical b q₀ (a i) (hb i)
  have hcoe (q : OrbitQuotient ℂ n) (i : Fin 4)
      (hi : selectedQuadruple a q i ≠ (b : OnePoint ℂ)) :
      ((c q i : ℂ) : OnePoint ℂ) = (g • selectedQuadruple a q) i := by
    change ((poleAffine b (selectedQuadruple a q i) : ℂ) : OnePoint ℂ) =
      ProjGenLinGroup.mk (OnePointMobiusTopology.poleMatrix b) • selectedQuadruple a q i
    rw [ProjectiveTriple.pgl_mk_smul]
    exact coe_poleAffine b (selectedQuadruple a q i) hi
  have hne (i j : Fin 4) (hij : i ≠ j) : c q₀ i ≠ c q₀ j := by
    intro he
    apply hij
    apply (g • selectedQuadruple a q₀).injective
    rw [← hcoe q₀ i (hb i), ← hcoe q₀ j (hb j), he]
  have hden : (c q₀ 3 - c q₀ 0) * (c q₀ 2 - c q₀ 1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hne 3 0 (by decide)))
      (sub_ne_zero.mpr (hne 2 1 (by decide)))
  have hR : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ω
      (fun q => ((c q 3 - c q 1) * (c q 2 - c q 0)) /
        ((c q 3 - c q 0) * (c q 2 - c q 1))) q₀ :=
    ((hc 3 |>.sub (hc 1)).mul (hc 2 |>.sub (hc 0))).div₀
      ((hc 3 |>.sub (hc 0)).mul (hc 2 |>.sub (hc 1))) hden
  have hev (i : Fin 4) : ∀ᶠ q : OrbitQuotient ℂ n in 𝓝 q₀,
      selectedQuadruple a q i ≠ (b : OnePoint ℂ) :=
    (continuous_selectedQuadruple_eval a i).continuousAt.eventually (eventually_ne_nhds (hb i))
  apply hR.congr_of_eventuallyEq
  filter_upwards [hev 0, hev 1, hev 2, hev 3] with q h0 h1 h2 h3
  have hinv := congrArg Subtype.val (ProjectiveQuadruple.crossRatio_smul g (selectedQuadruple a q))
  exact hinv.symm.trans (ProjectiveQuadruple.crossRatioValue_of_finite
    (g • selectedQuadruple a q) (c q 0) (c q 1) (c q 2) (c q 3)
    (hcoe q 0 h0).symm (hcoe q 1 h1).symm (hcoe q 2 h2).symm (hcoe q 3 h3).symm)


end WP.Geometry.ProjectiveConfiguration
