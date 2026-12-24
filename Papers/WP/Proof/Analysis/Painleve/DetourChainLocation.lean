import Papers.WP.Proof.Analysis.Painleve.DetourChainEndpoints

noncomputable section
namespace WP.Analysis.HuYanDetour
open Complex Set

/-- Every piece retains either two real endpoints in [0,L], or its actual
circle index and two actual arc angles. -/
def LocatedPiece (c : ℕ → ℝ) (n : ℕ) (r L : ℝ) (p : Piece) : Prop :=
  (∃ a∈Icc (0 : ℝ) L, ∃ b∈Icc (0 : ℝ) L, p=Piece.line (a : ℂ) (b : ℂ)) ∨
  ∃ i<n, ∃ a b : ℝ, p=Piece.arc (c i) r a b

theorem circlePiece_located (c : ℕ → ℝ) (n : ℕ) (r L : ℝ) {i : ℕ} (hi : i<n) :
    LocatedPiece c n r L (circlePiece c n r i) :=
  Or.inr ⟨i,hi,Real.pi-cutAngle r (previousGap c r i),cutAngle r (nextGap c n r i),rfl⟩

theorem connector_located {c : ℕ → ℝ} {n i : ℕ} {r L : ℝ}
    (hr : 0<r) (hc : MonotoneOn c (Iio n)) (hfirst : r ≤ c 0)
    (hupper : ∀ j<n, c j ≤ L) (hi : i+1<n) :
    LocatedPiece c n r L (connector (c i) r (c (i+1)-c i)) := by
  by_cases hgap : 2*r ≤ c (i+1)-c i
  · left
    have hci : r ≤ c i := hfirst.trans (hc (show 0∈Iio n by change 0<n; omega)
      (show i∈Iio n by change i<n; omega) (Nat.zero_le i))
    refine ⟨c i+r,⟨by linarith,?_⟩,c (i+1)-r,⟨by linarith,?_⟩,?_⟩
    · linarith [hupper (i+1) hi]
    · linarith [hupper (i+1) hi]
    · rw [connector,ite_eq_left hgap]
      congr 2
      ring
  · right
    exact ⟨i,by omega,cutAngle r (c (i+1)-c i),cutAngle r (c (i+1)-c i),by
      rw [connector,ite_eq_right hgap]⟩

theorem finalPiece_located {c : ℕ → ℝ} {n : ℕ} {r L : ℝ}
    (hr : 0<r) (hL : 0 ≤ L) (hc : MonotoneOn c (Iio n)) (hfirst : r ≤ c 0) (hn : 0<n) :
    LocatedPiece c n r L (finalPiece (c (n-1)) r L) := by
  by_cases hlast : c (n-1)+r ≤ L
  · left
    have hcn : r ≤ c (n-1) := hfirst.trans (hc hn (show n-1∈Iio n by change n-1<n; omega) (Nat.zero_le _))
    exact ⟨c (n-1)+r,⟨by linarith,hlast⟩,L,⟨hL,le_rfl⟩,by rw [finalPiece,ite_eq_left hlast]⟩
  · right
    exact ⟨n-1,by omega,0,0,by rw [finalPiece,ite_eq_right hlast]⟩

theorem incomingPiece_located {c : ℕ → ℝ} {n i : ℕ} {r L : ℝ}
    (hr : 0<r) (hL : 0 ≤ L) (hc : MonotoneOn c (Iio n)) (hfirst : r ≤ c 0)
    (hupper : ∀ j<n, c j ≤ L) (hn : 0<n) :
    LocatedPiece c n r L (incomingPiece c n r L i) := by
  by_cases h0 : i=0
  · subst i
    left
    refine ⟨0,⟨le_rfl,hL⟩,c 0-r,⟨by linarith,by linarith [hupper 0 hn]⟩,?_⟩
    rfl
  · rw [incomingPiece,ite_eq_right h0]
    by_cases hin : i<n
    · rw [ite_eq_left hin]
      have he : i-1+1=i := by omega
      have h := connector_located (i := i-1) hr hc hfirst hupper (by omega)
      simpa only [he] using h
    · rw [ite_eq_right hin]
      exact finalPiece_located hr hL hc hfirst hn

theorem chainPiece_located {c : ℕ → ℝ} {n k : ℕ} {r L : ℝ}
    (hr : 0<r) (hL : 0 ≤ L) (hc : MonotoneOn c (Iio n))
    (hfirst : 0<n → r ≤ c 0) (hupper : ∀ j<n, c j ≤ L) (hk : k<2*n+1) :
    LocatedPiece c n r L (chainPiece c n r L k) := by
  by_cases hn : n=0
  · subst n
    rw [chainPiece_empty]
    exact Or.inl ⟨0,⟨le_rfl,hL⟩,L,⟨hL,le_rfl⟩,rfl⟩
  · have hnp : 0<n := by omega
    rcases Nat.mod_two_eq_zero_or_one k with heven|hodd
    · have he : k=2*(k/2) := by omega
      rw [he,chainPiece_even hnp]
      exact incomingPiece_located hr hL hc (hfirst hnp) hupper hnp
    · have he : k=2*(k/2)+1 := by omega
      rw [he,chainPiece_odd hnp]
      exact circlePiece_located c n r L (by omega)

end WP.Analysis.HuYanDetour
