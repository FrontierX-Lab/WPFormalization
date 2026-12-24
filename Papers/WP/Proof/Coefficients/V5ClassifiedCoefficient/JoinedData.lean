import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.GraphSeries

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.ClassifiedCoefficient
open Set WP.External WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.StableGenusGamma WP.V5.Stage1.BoundaryGraph
open scoped BigOperators

def joinedDegrees {b w : ℕ} (q : Fin b → ℕ) (p : Fin w → ℕ) : Fin (b+w) → ℕ :=
  Fin.append q p

def joinedLengths {b w : ℕ} (q : Fin b → ℕ) (p : Fin w → ℕ)
    (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ) :
    ∀ i, Fin (joinedDegrees q p i) → ℝ :=
  Fin.addCases (fun i => by simpa only [joinedDegrees,Fin.append_left] using Lc i)
    (fun i => by simpa only [joinedDegrees,Fin.append_right] using Ls i)

def joinedGenus (b w N : ℕ) (a : Fin w → Fin (N+1)) : Fin (b+w) → ℕ :=
  Fin.append (fun _ : Fin b => 0) (natGenus w N a)

def joinedAllocations (b w N : ℕ) (p : Fin w → ℕ) : Finset (Fin (b+w) → ℕ) :=
  (stableGenusAllocations w N p).image (joinedGenus b w N)

lemma joinedGenus_injective (b w N : ℕ) : Function.Injective (joinedGenus b w N) := by
  intro a c he
  apply natGenus_injective w N
  funext i
  have h := congrFun he (Fin.natAdd b i)
  simpa only [joinedGenus,Fin.append_right] using h

lemma joinedAllocations_genus_sum (b w N : ℕ) (p : Fin w → ℕ)
    (a : Fin (b+w) → ℕ) (ha : a ∈ joinedAllocations b w N p) : (∑ i, a i) = N := by
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ha
  have hs := ((mem_stableGenusAllocations w N p r).mp hr).1
  rw [Fin.sum_univ_add]
  simpa only [joinedGenus,Fin.append_left,Fin.append_right,Finset.sum_const_zero,zero_add,natGenus] using hs

lemma joinedDegrees_positive {b w : ℕ} (q : Fin b → ℕ) (p : Fin w → ℕ)
    (hq : ∀ i, 1 ≤ q i) (hp : ∀ i, 1 ≤ p i) : ∀ i, 1 ≤ joinedDegrees q p i := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [joinedDegrees,Fin.append_left] using hq j
  · simpa only [joinedDegrees,Fin.append_right] using hp j

lemma joined_lengths_left_pair {b w : ℕ} (q : Fin b → ℕ) (p : Fin w → ℕ)
    (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ) (i : Fin b) :
    (⟨joinedDegrees q p (Fin.castAdd w i),joinedLengths q p Lc Ls (Fin.castAdd w i)⟩ :
      Σ n : ℕ, Fin n → ℝ) = ⟨q i,Lc i⟩ := by
  apply Sigma.ext (Fin.append_left q p i)
  dsimp only [joinedLengths]
  rw [Fin.addCases_left]
  exact cast_heq _ (Lc i)

lemma joined_lengths_right_pair {b w : ℕ} (q : Fin b → ℕ) (p : Fin w → ℕ)
    (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ) (i : Fin w) :
    (⟨joinedDegrees q p (Fin.natAdd b i),joinedLengths q p Lc Ls (Fin.natAdd b i)⟩ :
      Σ n : ℕ, Fin n → ℝ) = ⟨p i,Ls i⟩ := by
  apply Sigma.ext (Fin.append_right q p i)
  dsimp only [joinedLengths]
  rw [Fin.addCases_right]
  exact cast_heq _ (Ls i)

lemma joinedLengths_box {b w : ℕ} (q : Fin b → ℕ) (p : Fin w → ℕ)
    (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ) (L₀ : ℝ)
    (hc : ∀ i t, Lc i t ∈ Icc (0 : ℝ) L₀) (hs : ∀ i t, Ls i t ∈ Icc (0 : ℝ) L₀) :
    ∀ i t, joinedLengths q p Lc Ls i t ∈ Icc (0 : ℝ) L₀ := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have he := congrArg (fun s : Σ n : ℕ, Fin n → ℝ => ∀ t, s.2 t ∈ Icc (0 : ℝ) L₀)
      (joined_lengths_left_pair q p Lc Ls j)
    exact Eq.mpr he (hc j)
  · have he := congrArg (fun s : Σ n : ℕ, Fin n → ℝ => ∀ t, s.2 t ∈ Icc (0 : ℝ) L₀)
      (joined_lengths_right_pair q p Lc Ls j)
    exact Eq.mpr he (hs j)

/-- Exact finite vertex-product identity; the dependent slot lengths are
transported together with their actual degree indices. -/
lemma joined_vertex_product (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b w N : ℕ) (q : Fin b → ℕ) (p : Fin w → ℕ)
    (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ) (a : Fin w → Fin (N+1)) :
    (∏ i, boundarySeries P G (joinedGenus b w N a i) (joinedDegrees q p i)
      (joinedLengths q p Lc Ls i)) =
        capProductSeries P G b q Lc * ∏ i, boundarySeries P G (a i) (p i) (Ls i) := by
  rw [Fin.prod_univ_add]
  unfold capProductSeries
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp only [joinedGenus,Fin.append_left]
    exact congrArg (fun s : Σ n : ℕ, Fin n → ℝ => boundarySeries P G 0 s.1 s.2)
      (joined_lengths_left_pair q p Lc Ls i)
  · apply Finset.prod_congr rfl
    intro i _
    simp only [joinedGenus,Fin.append_right,natGenus]
    exact congrArg (fun s : Σ n : ℕ, Fin n → ℝ => boundarySeries P G (a i) s.1 s.2)
      (joined_lengths_right_pair q p Lc Ls i)

end WP.V5.Stage1.ClassifiedCoefficient
