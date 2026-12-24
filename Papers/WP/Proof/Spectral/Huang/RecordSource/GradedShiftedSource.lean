import Papers.WP.Proof.Spectral.Huang.Classical.LocalShiftedVolume

noncomputable section
universe u v
namespace WP.V5.Spectral.RecordsProof
open WP WP.External WP.V5.Spectral.RetainedProof Real Finset

/-- The exact p=n+2H0-delta source ratio with ell final physical boundaries.
No truncation order enters this ratio or its canonical inverse-limit Q_j. -/
def sourceShiftedRatio {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (n H δ ell : ℕ) (x : Fin ell → ℝ) (g : ℕ) : ℝ :=
  localShiftedRatio G n H (n+2*H-δ-ell) ell x g

def sourceShiftedCoefficient {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (n H δ ell : ℕ) (x : Fin ell → ℝ) (j : ℕ) : ℝ :=
  localShiftedCoefficient G n H δ (n+2*H-δ-ell) ell x j

/-- Source records(a), the entire graded shifted-volume display and coefficient
bound, at exactly its computed marked count p. The positivity of p supplies
all subtraction side conditions, rather than adding a numerical restriction. -/
theorem source_graded_shifted_volume {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ C : ℕ,2≤C ∧ ∀(J H δ n ell : ℕ)(x : Fin ell → ℝ),
      1≤δ → 1≤n+2*H-δ → ell≤n+2*H-δ → (∀i,0≤x i) →
      let L := J+H+δ+1
      (∀g : ℕ,(((C*L:ℕ):ℝ)^C*(n+1:ℝ)≤g) →
        |sourceShiftedRatio G n H δ ell x g-
          ((8*Real.pi^2)^δ*(g:ℝ)^δ)⁻¹*(∑j∈Finset.range (J+1),sourceShiftedCoefficient G n H δ ell x j/(g:ℝ)^j)|≤
          (1/(g:ℝ)^(δ+J+1))*(n+1:ℝ)^(J+1)*(((C*L:ℕ):ℝ)^(C*(J+1)))*
            (1+∑i,x i)^(2*J+2)*exp ((∑i,x i)/2)) ∧
      ∀j:ℕ,j≤J → |sourceShiftedCoefficient G n H δ ell x j|≤
        (n+1:ℝ)^j*(((C*L:ℕ):ℝ)^(C*j))*(1+∑i,x i)^(2*j)*exp ((∑i,x i)/2) := by
  obtain ⟨C,hC,hlocal⟩ := local_shifted_volume_classical G
  refine ⟨C,hC,?_⟩
  intro J H δ n ell x hδ hp hell hx
  exact hlocal J H δ n (n+2*H-δ-ell) ell x hδ (by omega) (by omega) hx

/-- The auxiliary boundary/handle source thresholds are linear in the ambient
cusp budget under the source bounds p<=n+3t and order<=t. This proves the
threshold comparison itself, independent of any assumed expansion result. -/
theorem source_auxiliary_threshold (c C t J p n : ℕ) (_hc : 1≤c) (hC : 4≤C)
    (hcC : 2*c≤C) (ht : 1≤t) (hJ : J≤t) (hp : p≤n+3*t) :
    (((c*(J+1):ℕ):ℝ)^c)*(p+1:ℝ)≤(((C*t:ℕ):ℝ)^C)*(n+1:ℝ) := by
  have hbaseN : c*(J+1)≤C*t := by nlinarith
  have hbase : ((c*(J+1):ℕ):ℝ)≤((C*t:ℕ):ℝ) := by exact_mod_cast hbaseN
  have hct : 3*t+1≤C*t := by nlinarith
  have hmul : n≤(C*t)*n := by
    simpa only [one_mul] using Nat.mul_le_mul_right n (show 1≤C*t by nlinarith)
  have hsizeN : p+1≤(C*t)*(n+1) := by nlinarith
  have hsize : (p+1:ℝ)≤((C*t:ℕ):ℝ)*(n+1:ℝ) := by exact_mod_cast hsizeN
  have hbig : (1:ℝ)≤((C*t:ℕ):ℝ) := by exact_mod_cast (show 1≤C*t by nlinarith)
  have hpower : ((c*(J+1):ℕ):ℝ)^c≤((C*t:ℕ):ℝ)^c := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase c
  calc
    _ ≤ ((C*t:ℕ):ℝ)^c*(((C*t:ℕ):ℝ)*(n+1:ℝ)) := mul_le_mul hpower hsize (by positivity) (by positivity)
    _ = ((C*t:ℕ):ℝ)^(c+1)*(n+1:ℝ) := by rw [pow_succ];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbig (by omega)) (by positivity)
end WP.V5.Spectral.RecordsProof
