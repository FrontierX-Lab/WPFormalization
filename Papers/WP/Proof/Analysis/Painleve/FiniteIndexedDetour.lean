import Papers.WP.Proof.Analysis.Painleve.FiniteDetour

noncomputable section
namespace WP.Analysis.HuYanDetour
open Complex Set
open scoped BigOperators

/-- Extension is used only as finite-index bookkeeping; values at indices
outside the actual finite family never enter a conclusion about a bad circle. -/
def extendCenters {n : ℕ} (c : Fin n → ℝ) (i : ℕ) : ℝ := by
  classical
  exact if hi : i<n then c ⟨i,hi⟩ else 0

theorem extendCenters_eq {n : ℕ} (c : Fin n → ℝ) {i : ℕ} (hi : i<n) :
    extendCenters c i=c ⟨i,hi⟩ := by
  classical
  simp only [extendCenters,dite_eq_left hi]

def finiteEndpoint {n : ℕ} (c : Fin n → ℝ) (r L : ℝ) : ℝ :=
  if hn : 0<n then max L (c ⟨n-1,by omega⟩+r) else L

def FiniteLocatedPiece {n : ℕ} (c : Fin n → ℝ) (r L : ℝ) (p : Piece) : Prop :=
  (∃ a∈Icc (0 : ℝ) L, ∃ b∈Icc (0 : ℝ) L, p=Piece.line (a : ℂ) (b : ℂ)) ∨
  ∃ i : Fin n, ∃ a b : ℝ, p=Piece.arc (c i) r a b

theorem chainEnd_extendCenters {n : ℕ} (c : Fin n → ℝ) (r L : ℝ) :
    chainEnd (extendCenters c) n r L=finiteEndpoint c r L := by
  by_cases hn : 0<n
  · rw [chainEnd,ite_eq_right (by omega : n≠0),finiteEndpoint,dite_eq_left hn,
      extendCenters_eq c (show n-1<n by omega)]
  · have hn0 : n=0 := by omega
    subst n
    simp only [chainEnd,finiteEndpoint,lt_self_iff_false,dite_false]
    rfl

/-- The complete finite detour for literally Fin-indexed centers. Adjacent
spacing, sorted centers and the first-center margin are the only geometric
inputs. Endpoint joins, all-circle avoidance, actual labels and the sharp
π*L cost bound are proved for the explicitly constructed pieces. -/
theorem exists_finite_indexed_detour {n : ℕ} (c : Fin n → ℝ) (r L : ℝ)
    (hr : 0<r) (hL : 0≤L) (hc : Monotone c)
    (hfirst : ∀ hn : 0<n, r≤c ⟨0,hn⟩) (hupper : ∀ i, c i≤L)
    (hgap : ∀ (i : ℕ) (hi : i+1<n), r<c ⟨i+1,hi⟩-c ⟨i,by omega⟩) :
    ∃ P : Fin (2*n+1) → Piece,
      (P 0).eval 0=0 ∧ (P (Fin.last (2*n))).eval 1=(finiteEndpoint c r L : ℝ) ∧
      (∀ k : Fin (2*n), (P k.castSucc).eval 1=(P k.succ).eval 0) ∧
      (∀ k, FiniteLocatedPiece c r L (P k)) ∧
      (∀ k, ∀ t∈Icc (0 : ℝ) 1, ∀ j : Fin n, r≤‖(P k).eval t-(c j : ℂ)‖) ∧
      (∑ k, (P k).cost)≤Real.pi*L := by
  have hmono : MonotoneOn (extendCenters c) (Iio n) := by
    intro i hi j hj hij
    rw [extendCenters_eq c hi,extendCenters_eq c hj]
    exact hc (show (⟨i,hi⟩ : Fin n)≤⟨j,hj⟩ from hij)
  have hfirst' : 0<n → r≤extendCenters c 0 := by
    intro hn
    rw [extendCenters_eq c hn]
    exact hfirst hn
  have hupper' : ∀ i<n, extendCenters c i≤L := by
    intro i hi
    rw [extendCenters_eq c hi]
    exact hupper _
  have hgap' : ∀ i, i+1<n → r<extendCenters c (i+1)-extendCenters c i := by
    intro i hi
    rw [extendCenters_eq c hi,extendCenters_eq c (show i<n by omega)]
    exact hgap i hi
  obtain ⟨P,hstart,hend,hjoin,hloc,havoid,hcost⟩ :=
    exists_finite_detour (extendCenters c) n r L hr hL hmono hfirst' hupper' hgap'
  refine ⟨P,hstart,?_,hjoin,?_,?_,hcost⟩
  · simpa only [chainEnd_extendCenters] using hend
  · intro k
    rcases hloc k with hline|⟨i,hi,a,b,he⟩
    · exact Or.inl hline
    · refine Or.inr ⟨⟨i,hi⟩,a,b,?_⟩
      simpa only [extendCenters_eq c hi] using he
  · intro k t ht j
    have h := havoid k t ht j j.2
    simpa only [extendCenters_eq c j.2] using h

end WP.Analysis.HuYanDetour
