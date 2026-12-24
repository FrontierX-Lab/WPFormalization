import Papers.WP.Proof.Geometry.ProjectiveConfigurationSmooth

/-! Actual label restrictions and their analytic descent. An injection of the
remaining labels keeps the first three normalization labels fixed, and may
forget or reorder any of the remaining labels. No claim about changes of the
three normalization labels is made in this module. -/

noncomputable section
namespace WP.Geometry.ProjectiveConfiguration

open Matrix OnePoint Set Topology
open scoped Manifold ContDiff

variable {K : Type*} [Field K] [DecidableEq K] {l m n : ℕ}

/-- Label injection fixing the first three labels and applying `e` to the rest. -/
def retainedLabels (e : Fin m ↪ Fin n) : Fin (3 + m) ↪ Fin (3 + n) :=
  finSumFinEquiv.symm.toEmbedding.trans
    ((Function.Embedding.sumMap (Function.Embedding.refl (Fin 3)) e).trans
      finSumFinEquiv.toEmbedding)

@[simp] theorem retainedLabels_first (e : Fin m ↪ Fin n) (i : Fin 3) :
    retainedLabels e (Fin.castAdd m i) = Fin.castAdd n i := by
  change finSumFinEquiv
    ((Function.Embedding.sumMap (Function.Embedding.refl (Fin 3)) e)
      (finSumFinEquiv.symm (Fin.castAdd m i))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

@[simp] theorem retainedLabels_tail (e : Fin m ↪ Fin n) (i : Fin m) :
    retainedLabels e (Fin.natAdd 3 i) = Fin.natAdd 3 (e i) := by
  change finSumFinEquiv
    ((Function.Embedding.sumMap (Function.Embedding.refl (Fin 3)) e)
      (finSumFinEquiv.symm (Fin.natAdd 3 i))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- Restriction of the genuine configuration embedding to the retained labels. -/
def restrictConfiguration (e : Fin m ↪ Fin n) (p : Configuration K n) : Configuration K m :=
  (retainedLabels e).trans p

@[simp] theorem restrictConfiguration_smul (e : Fin m ↪ Fin n)
    (g : ProjGenLinGroup (Fin 2) K) (p : Configuration K n) :
    restrictConfiguration e (g • p) = g • restrictConfiguration e p := rfl

omit [Field K] [DecidableEq K] in
@[simp] theorem firstTriple_restrictConfiguration (e : Fin m ↪ Fin n) (p : Configuration K n) :
    firstTriple (restrictConfiguration e p) = firstTriple p := by
  ext i
  change p (retainedLabels e (Fin.castAdd m i)) = p (Fin.castAdd n i)
  rw [retainedLabels_first]

@[simp] theorem normalizer_restrictConfiguration (e : Fin m ↪ Fin n) (p : Configuration K n) :
    normalizer (restrictConfiguration e p) = normalizer p := by
  simp [normalizer]

theorem normalized_restrict_tail (e : Fin m ↪ Fin n) (p : Configuration K n) (i : Fin m) :
    normalized (restrictConfiguration e p) (Fin.natAdd 3 i) =
      normalized p (Fin.natAdd 3 (e i)) := by
  change normalizer (restrictConfiguration e p) • p (retainedLabels e (Fin.natAdd 3 i)) = _
  rw [normalizer_restrictConfiguration, retainedLabels_tail]
  rfl

@[simp] theorem coordinates_restrictConfiguration (e : Fin m ↪ Fin n) (p : Configuration K n) :
    coordinates (restrictConfiguration e p) = e.trans (coordinates p) := by
  ext i
  apply OnePoint.coe_injective
  change ((coordinates (restrictConfiguration e p) i).val : OnePoint K) =
    ((coordinates p (e i)).val : OnePoint K)
  rw [coe_coordinates, coe_coordinates, normalized_restrict_tail]

/-- The map on actual orbit classes induced by restriction of configurations. -/
def forget (e : Fin m ↪ Fin n) : OrbitQuotient K n → OrbitQuotient K m :=
  Quotient.map (restrictConfiguration e) (by
    intro p q h
    apply Quotient.exact
    apply (projection_eq_iff _ _).mpr
    obtain ⟨g, hg⟩ := (projection_eq_iff p q).mp (Quotient.sound h)
    refine ⟨g, ?_⟩
    rw [← restrictConfiguration_smul, hg])

@[simp] theorem forget_projection (e : Fin m ↪ Fin n) (p : Configuration K n) :
    forget e (projection p) = projection (restrictConfiguration e p) := rfl

@[simp] theorem quotientCoordinates_forget (e : Fin m ↪ Fin n) (q : OrbitQuotient K n) :
    quotientCoordinates (forget e q) = e.trans (quotientCoordinates q) :=
  Quotient.inductionOn q (fun p => coordinates_restrictConfiguration e p)

@[simp] theorem forget_refl (q : OrbitQuotient K n) :
    forget (Function.Embedding.refl (Fin n)) q = q := by
  apply (quotientEquivParameter (K := K) (n := n)).injective
  change quotientCoordinates _ = quotientCoordinates _
  rw [quotientCoordinates_forget]
  rfl

theorem forget_comp (e : Fin l ↪ Fin m) (f : Fin m ↪ Fin n) (q : OrbitQuotient K n) :
    forget e (forget f q) = forget (e.trans f) q := by
  apply (quotientEquivParameter (K := K) (n := l)).injective
  change quotientCoordinates _ = quotientCoordinates _
  rw [quotientCoordinates_forget, quotientCoordinates_forget, quotientCoordinates_forget]
  rfl

@[simp] theorem complexCoordinates_forget (e : Fin m ↪ Fin n) (q : OrbitQuotient ℂ n)
    (i : Fin m) : complexCoordinates m (forget e q) i = complexCoordinates n q (e i) := by
  simp only [complexCoordinates_apply, quotientCoordinates_forget]
  rfl

theorem forget_complex_analytic (e : Fin m ↪ Fin n) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (forget (K := ℂ) e) := by
  have hlin : ContDiff ℂ ω (fun z : Fin n → ℂ => fun i : Fin m => z (e i)) :=
    contDiff_pi.mpr (fun i => contDiff_apply ℂ ℂ (e i))
  have hc : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω
      (complexCoordinates m ∘ forget (K := ℂ) e) := by
    have h := hlin.contMDiff.comp (complexCoordinates_analytic n)
    convert h using 1
    ext q i
    exact complexCoordinates_forget e q i
  exact hc.of_comp_isOpenEmbedding (complexCoordinates_isOpenEmbedding m)

theorem forget_real_analytic (e : Fin m ↪ Fin n) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin m → ℂ) ω (forget (K := ℂ) e) := by
  have hlin : ContDiff ℝ ω (fun z : Fin n → ℂ => fun i : Fin m => z (e i)) :=
    contDiff_pi.mpr (fun i => contDiff_apply ℝ ℂ (e i))
  have hc : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin m → ℂ) ω
      (complexCoordinates m ∘ forget (K := ℂ) e) := by
    have h := hlin.contMDiff.comp (realCoordinates_analytic n)
    convert h using 1
    ext q i
    exact complexCoordinates_forget e q i
  exact hc.of_comp_isOpenEmbedding (complexCoordinates_isOpenEmbedding m)

theorem forget_measurable (e : Fin m ↪ Fin n) : Measurable (forget (K := ℂ) e) :=
  (forget_complex_analytic e).continuous.measurable

/-- Actual relabeling of the remaining labels, fixing the three anchors. -/
def relabelHomeomorph (e : Equiv.Perm (Fin n)) : OrbitQuotient ℂ n ≃ₜ OrbitQuotient ℂ n where
  toFun := forget e.toEmbedding
  invFun := forget e.symm.toEmbedding
  left_inv q := by
    rw [forget_comp]
    have he : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl (Fin n) := by
      apply Function.Embedding.ext
      intro i
      exact e.apply_symm_apply i
    rw [he, forget_refl]
  right_inv q := by
    rw [forget_comp]
    have he : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl (Fin n) := by
      apply Function.Embedding.ext
      intro i
      exact e.symm_apply_apply i
    rw [he, forget_refl]
  continuous_toFun := (forget_complex_analytic e.toEmbedding).continuous
  continuous_invFun := (forget_complex_analytic e.symm.toEmbedding).continuous

theorem relabel_complex_analytic (e : Equiv.Perm (Fin n)) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (relabelHomeomorph e) :=
  forget_complex_analytic e.toEmbedding

theorem relabel_symm_complex_analytic (e : Equiv.Perm (Fin n)) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (relabelHomeomorph e).symm :=
  forget_complex_analytic e.symm.toEmbedding


end WP.Geometry.ProjectiveConfiguration
