import Papers.WP.Proof.Geometry.ProjectiveAnchorAnalytic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Arbitrary actual label restrictions and all changes of normalization anchors.
The maps descend from the original PGL₂ action. The resulting charts belong to
the same maximal analytic atlas, without installing another topology or atlas. -/

noncomputable section
namespace WP.Geometry.ProjectiveConfiguration

open Matrix Set Topology IsManifold
open scoped Manifold ContDiff

variable {K : Type*} [Field K] [DecidableEq K] {l m n : ℕ}

def restrictAllConfiguration (a : Fin (3 + m) ↪ Fin (3 + n))
    (p : Configuration K n) : Configuration K m := a.trans p

@[simp] theorem restrictAllConfiguration_smul (a : Fin (3 + m) ↪ Fin (3 + n))
    (g : ProjGenLinGroup (Fin 2) K) (p : Configuration K n) :
    restrictAllConfiguration a (g • p) = g • restrictAllConfiguration a p := rfl

/-- Actual orbit map induced by any injection of all labels; anchors may change. -/
def allForget (a : Fin (3 + m) ↪ Fin (3 + n)) : OrbitQuotient K n → OrbitQuotient K m :=
  Quotient.map (restrictAllConfiguration a) (by
    intro p q h
    apply Quotient.exact
    apply (projection_eq_iff _ _).mpr
    obtain ⟨g, hg⟩ := (projection_eq_iff p q).mp (Quotient.sound h)
    refine ⟨g, ?_⟩
    rw [← restrictAllConfiguration_smul, hg])

@[simp] theorem allForget_projection (a : Fin (3 + m) ↪ Fin (3 + n))
    (p : Configuration K n) :
    allForget a (projection p) = projection (a.trans p) := rfl

@[simp] theorem allForget_refl (q : OrbitQuotient K n) :
    allForget (Function.Embedding.refl (Fin (3 + n))) q = q :=
  Quotient.inductionOn q (fun _ => rfl)

theorem allForget_comp (a : Fin (3 + l) ↪ Fin (3 + m)) (b : Fin (3 + m) ↪ Fin (3 + n))
    (q : OrbitQuotient K n) : allForget a (allForget b q) = allForget (a.trans b) q :=
  Quotient.inductionOn q (fun _ => rfl)

theorem allForget_retainedLabels (a : Fin m ↪ Fin n) :
    allForget (K := K) (retainedLabels a) = forget a := rfl

theorem allForget_coordinate (a : Fin (3 + m) ↪ Fin (3 + n)) (q : OrbitQuotient ℂ n)
    (i : Fin m) : complexCoordinates m (allForget a q) i =
      ProjectiveQuadruple.crossRatioValue (selectedQuadruple ((fourLabels i).trans a) q) := by
  calc
    _ = complexCoordinates m (allForget a (projection (canonicalRepresentative q))) i := by
      rw [projection_canonicalRepresentative]
    _ = _ := rfl

/-- Analyticity of actual forgetting maps, with any retained labels as anchors. -/
theorem allForget_complex_analytic (a : Fin (3 + m) ↪ Fin (3 + n)) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (allForget (K := ℂ) a) := by
  have hc : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω
      (complexCoordinates m ∘ allForget (K := ℂ) a) := by
    apply contMDiff_pi_space.mpr
    intro i
    simpa only [Function.comp_apply, allForget_coordinate] using
      selected_crossRatio_analytic ((fourLabels i).trans a)
  exact hc.of_comp_isOpenEmbedding (complexCoordinates_isOpenEmbedding m)

theorem allForget_measurable (a : Fin (3 + m) ↪ Fin (3 + n)) :
    Measurable (allForget (K := ℂ) a) := (allForget_complex_analytic a).continuous.measurable

/-- Relabeling by every permutation of all labels, including the original anchors. -/
def allRelabelHomeomorph (a : Equiv.Perm (Fin (3 + n))) :
    OrbitQuotient ℂ n ≃ₜ OrbitQuotient ℂ n where
  toFun := allForget a.toEmbedding
  invFun := allForget a.symm.toEmbedding
  left_inv q := by
    rw [allForget_comp]
    have he : a.symm.toEmbedding.trans a.toEmbedding = Function.Embedding.refl (Fin (3 + n)) := by
      apply Function.Embedding.ext
      intro i
      exact a.apply_symm_apply i
    rw [he, allForget_refl]
  right_inv q := by
    rw [allForget_comp]
    have he : a.toEmbedding.trans a.symm.toEmbedding = Function.Embedding.refl (Fin (3 + n)) := by
      apply Function.Embedding.ext
      intro i
      exact a.symm_apply_apply i
    rw [he, allForget_refl]
  continuous_toFun := (allForget_complex_analytic a.toEmbedding).continuous
  continuous_invFun := (allForget_complex_analytic a.symm.toEmbedding).continuous

theorem allRelabel_complex_analytic (a : Equiv.Perm (Fin (3 + n))) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (allRelabelHomeomorph a) :=
  allForget_complex_analytic a.toEmbedding

theorem allRelabel_symm_complex_analytic (a : Equiv.Perm (Fin (3 + n))) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (allRelabelHomeomorph a).symm :=
  allForget_complex_analytic a.symm.toEmbedding

/-- Normalized coordinates obtained after choosing a new ordering of all labels. -/
def anchorChart (a : Equiv.Perm (Fin (3 + n))) :
    OpenPartialHomeomorph (OrbitQuotient ℂ n) (Fin n → ℂ) :=
  (allRelabelHomeomorph a).toOpenPartialHomeomorph.trans (complexGlobalChart n)

@[simp] theorem anchorChart_source (a : Equiv.Perm (Fin (3 + n))) :
    (anchorChart a).source = univ := by
  simp [anchorChart]

@[simp] theorem anchorChart_target (a : Equiv.Perm (Fin (3 + n))) :
    (anchorChart a).target = affineLocus ℂ n := by
  simp [anchorChart]

@[simp] theorem anchorChart_apply (a : Equiv.Perm (Fin (3 + n))) (q : OrbitQuotient ℂ n) :
    anchorChart a q = complexCoordinates n (allForget a.toEmbedding q) := rfl

theorem anchorChart_analytic (a : Equiv.Perm (Fin (3 + n))) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (anchorChart a) :=
  (complexCoordinates_analytic n).comp (allRelabel_complex_analytic a)

theorem anchorChart_symm_analyticOn (a : Equiv.Perm (Fin (3 + n))) :
    ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (anchorChart a).symm (affineLocus ℂ n) :=
  (allRelabel_symm_complex_analytic a).comp_contMDiffOn (complexGlobalChart_symm_analyticOn n)

/-- Every choice of ordered anchors lies in the same existing maximal analytic atlas. -/
theorem anchorChart_mem_maximalAtlas (a : Equiv.Perm (Fin (3 + n))) :
    anchorChart a ∈ maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω (OrbitQuotient ℂ n) := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (anchorChart_analytic a).contMDiffOn
  · rw [anchorChart_target]
    exact anchorChart_symm_analyticOn a

theorem anchorChart_transition_analytic (a b : Equiv.Perm (Fin (3 + n))) :
    ContDiffOn ℂ ω ((anchorChart a).symm.trans (anchorChart b))
      ((anchorChart a).symm.trans (anchorChart b)).source := by
  have h := ((anchorChart_analytic b).comp_contMDiffOn (anchorChart_symm_analyticOn a)).contDiffOn
  apply h.mono
  intro z hz
  simpa using hz.1


end WP.Geometry.ProjectiveConfiguration
