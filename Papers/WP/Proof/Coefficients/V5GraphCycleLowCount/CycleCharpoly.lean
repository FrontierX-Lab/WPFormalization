import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.FrequencyCharacter

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open Matrix Finset Polynomial

lemma real_matrix_mulVec_re {n : Type*} [Fintype n] (A : Matrix n n ℝ) (f : n→ℂ) (i : n) :
    (((A.map Complex.ofReal)*ᵥf) i).re=(A*ᵥ(fun j => (f j).re)) i := by
  simp [mulVec,dotProduct,Complex.mul_re]

lemma real_matrix_mulVec_im {n : Type*} [Fintype n] (A : Matrix n n ℝ) (f : n→ℂ) (i : n) :
    (((A.map Complex.ofReal)*ᵥf) i).im=(A*ᵥ(fun j => (f j).im)) i := by
  simp [mulVec,dotProduct,Complex.mul_im]

def complexCycleLaplacian (m : ℕ) [NeZero m] : Matrix (ZMod m) (ZMod m) ℂ :=
  (cycleLaplacian m).map Complex.ofReal

lemma complexCycleLaplacian_mulVec (m : ℕ) [NeZero m] (f : ZMod m→ℂ) (i : ZMod m) :
    (complexCycleLaplacian m*ᵥf) i=2*f i-f (i-1)-f (i+1) := by
  apply Complex.ext
  · simp [complexCycleLaplacian,real_matrix_mulVec_re,cycleLaplacian_mulVec,Complex.mul_re]
  · simp [complexCycleLaplacian,real_matrix_mulVec_im,cycleLaplacian_mulVec,Complex.mul_im]

lemma cycleLaplacian_dft_conjugate (m : ℕ) [NeZero m] :
    (ZMod.dft (N:=m) (E:=ℂ)).conj (Matrix.toLin' (complexCycleLaplacian m))=
      Matrix.toLin' (diagonal (fun k : ZMod m => (cycleFrequencyValue m k.val:ℂ))) := by
  apply LinearMap.ext
  intro f
  funext k
  change ZMod.dft (complexCycleLaplacian m*ᵥ(ZMod.dft.symm f)) k=
    (diagonal (fun k : ZMod m => (cycleFrequencyValue m k.val:ℂ))*ᵥf) k
  have he : complexCycleLaplacian m*ᵥ(ZMod.dft.symm f)=
      (fun j => 2*(ZMod.dft.symm f) j-(ZMod.dft.symm f) (j-1)-(ZMod.dft.symm f) (j+1)) :=
    funext (complexCycleLaplacian_mulVec m _)
  rw [he,dft_cycle_frequency,LinearEquiv.apply_symm_apply]
  simp [mulVec,dotProduct,diagonal]

lemma complexCycleLaplacian_charpoly (m : ℕ) [NeZero m] :
    (complexCycleLaplacian m).charpoly=
      ∏ k : ZMod m,(X-C (cycleFrequencyValue m k.val:ℂ)) := by
  have hh := (ZMod.dft (N:=m) (E:=ℂ)).charpoly_conj (Matrix.toLin' (complexCycleLaplacian m))
  rw [cycleLaplacian_dft_conjugate,Matrix.charpoly_toLin',Matrix.charpoly_toLin',Matrix.charpoly_diagonal] at hh
  exact hh.symm

lemma cycleLaplacian_charpoly (m : ℕ) [NeZero m] :
    (cycleLaplacian m).charpoly=
      ∏ k : ZMod m,(X-C (cycleFrequencyValue m k.val)) := by
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  have hh := complexCycleLaplacian_charpoly m
  change ((cycleLaplacian m).map (Complex.ofRealHom : ℝ→ℂ)).charpoly=_ at hh
  rw [Matrix.charpoly_map] at hh
  simpa only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Complex.ofRealHom_eq_coe] using hh

end WP.V5.CoefficientsVolume.GraphCycleLowCount
