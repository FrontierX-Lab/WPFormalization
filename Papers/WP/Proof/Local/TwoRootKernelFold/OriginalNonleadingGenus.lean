import Papers.WP.Proof.Combinatorics.RootedProfile.Ratio
import Papers.WP.Proof.Combinatorics.RootedNonleading.Weighted

/-! Match the signed profile's exterior coordinates with the complete original nonleading family. -/

noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators

namespace WP.V5.Stage1.PairKernelFold

open WP.External WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile WP.V5.Stage1.RootedNonleading

variable {r q : ℕ}

/-- Every original nonleading full allocation, expressed in the fixed exterior order. -/
def nonleadingExteriorGenus (T : CutSkeleton r q) (U : Finset (Fin q))
    (h : Fin q → ℕ) (g : ℕ) : Finset (Fin (Finset.univ \ U).card → ℕ) :=
  (nonleadingGenusFamily T U h (g := g)).image (outsideGenus U)

theorem nonleading_exterior_genus_sum (T : CutSkeleton r q) (hT : T.Connected)
    (U : Finset (Fin q)) (h : Fin q → ℕ) (g : ℕ)
    (a : Fin (Finset.univ \ U).card → ℕ) (ha : a ∈ nonleadingExteriorGenus T U h g) :
    (∑ i, a i) = g - genusDeficit r q U h := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  have ⟨hroot,hEuler⟩ := (completeGenusFamily_exact T hT U h g b).mp (Finset.mem_filter.mp hb).1
  have hRootSum : (∑ i ∈ U, b i) = ∑ i ∈ U, h i := Finset.sum_congr rfl hroot
  have hParts := Finset.sum_sdiff (f := b) (Finset.subset_univ U)
  have hBalance := genusDeficit_balance T hT U h
  unfold outsideGenus
  rw [sum_outside]
  omega

/-- Re-expanding the exact exterior coordinates restores the original complete nonleading kernel. -/
theorem nonleading_exterior_profile_kernel (P : PsiTheory) (G : WeilPeterssonGeometry P)
    (T : CutSkeleton r q) (hT : T.Connected) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (g n : ℕ) (x : Fin r → ℝ) :
    profileKernel P G T U h d g n (nonleadingExteriorGenus T U h g) x =
      nonleadingKernel (G := G) T U h d x (g := g) (n := n) := by
  have hFamily : profileGenusFamily r U h g (nonleadingExteriorGenus T U h g) =
      nonleadingGenusFamily T U h (g := g) := by
    ext a
    rw [profileGenusFamily_exact T hT U h g _ (nonleading_exterior_genus_sum T hT U h g)]
    constructor
    · rintro ⟨hra,_,ha⟩
      obtain ⟨b,hb,hEq⟩ := Finset.mem_image.mp ha
      have hrb := ((completeGenusFamily_exact T hT U h g b).mp (Finset.mem_filter.mp hb).1).1
      have hab : b = a := by
        rw [← assemble_recover U h b hrb,← assemble_recover U h a hra]
        exact congrArg (assemble U h) hEq
      rwa [← hab]
    · intro ha
      have ⟨hRoot,hEuler⟩ :=
        (completeGenusFamily_exact T hT U h g a).mp (Finset.mem_filter.mp ha).1
      exact ⟨hRoot,hEuler,Finset.mem_image_of_mem (outsideGenus U) ha⟩
  simp only [profileKernel,nonleadingKernel,hFamily]

end WP.V5.Stage1.PairKernelFold
