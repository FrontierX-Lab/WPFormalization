import Papers.WP.Proof.Spectral.Huang.RawUpper.RawTailDomainDefinitions

noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
universe u v
namespace WP.V5.Spectral
open WP.External Real Finset
abbrev SeparatingAllocation (g n : ℕ) :=
  {q : Fin (g + 1) × Fin (n + 1) //
    3 ≤ 2 * (q.1 : ℕ) + (q.2 : ℕ) + 1 ∧
    3 ≤ 2 * (g - q.1) + (n - q.2) + 1}

def separatingDeficit {g n : ℕ} (q : SeparatingAllocation g n) : ℕ :=
  min (2 * (q.val.1 : ℕ) + (q.val.2 : ℕ) - 1)
    (2 * (g - q.val.1) + (n - q.val.2) - 1)

def separatingWeight {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {g n : ℕ} (q : SeparatingAllocation g n) (x : ℝ) : ℝ :=
  (Nat.choose n q.val.2 : ℝ) *
    (wpVolume G q.val.1 (q.val.2 + 1) (Fin.append (fun _ => 0) (fun _ : Fin 1 => x)) *
      wpVolume G (g - q.val.1) (n - q.val.2 + 1)
        (Fin.append (fun _ => 0) (fun _ : Fin 1 => x))) / cuspVolume G g n

def orderedSeparatingTail {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g n r : ℕ) (x : ℝ) : ℝ :=
  ∑ q : SeparatingAllocation g n, if r ≤ separatingDeficit q then separatingWeight G q x else 0

def separatingNearTail {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g n r J : ℕ) : ℝ :=
  ∑ q : SeparatingAllocation g n,
    if r ≤ separatingDeficit q ∧ separatingDeficit q ≤ J then separatingWeight G q 0 else 0

def separatingDeepTail {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g n r J : ℕ) : ℝ :=
  ∑ q : SeparatingAllocation g n,
    if r ≤ separatingDeficit q ∧ J < separatingDeficit q then separatingWeight G q 0 else 0

lemma orderedSeparatingTail_split {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g n r J : ℕ) : orderedSeparatingTail G g n r 0 =
      separatingNearTail G g n r J + separatingDeepTail G g n r J := by
  unfold orderedSeparatingTail separatingNearTail separatingDeepTail
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  by_cases hr : r ≤ separatingDeficit q <;> by_cases hJ : separatingDeficit q ≤ J <;>
    simp [hr, hJ]


end WP.V5.Spectral
