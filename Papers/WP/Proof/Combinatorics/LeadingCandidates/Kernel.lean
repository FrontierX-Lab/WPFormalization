import Papers.WP.Proof.Combinatorics.LeadingCandidates.Degrees
import Papers.WP.Proof.Combinatorics.RootedLeading.Source

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal
universe u v w z
namespace WP.V5.Stage1.LeadingCandidates
open Set MeasureTheory WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedClasses
open WP.V5.Stage1.RootedLeading

/-- The literal original leading kernel is a fixed finite sum over ORIGINAL
root candidates, independent of g,n. Every original cusp label remains in
the actual same-G rootCuspKernel; no root enumeration/result field is given. -/
theorem leading_kernel_candidate_sum (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h d : Fin q → ℕ)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (g n : ℕ) (hg : 1 ≤ g) (x : Fin r → ℝ) :
    leadingKernel (G:=G) S U h d x (g:=g) (n:=n)=
      ∑ root∈leadingCandidates S U h, rootCuspKernel P G S U d (parentGenus root g) n x := by
  unfold leadingKernel
  rw [leading_genus_family_eq_image S hS U hU h hCover g hg]
  exact Finset.sum_image (fun _ _ _ _ he => parentGenus_injective g hg he)

/-- Actual complete leading class volume sum has the ORIGINAL fixed-root
candidate expansion, with source-range class independence already proved. -/
theorem actual_leading_class_candidate_sum
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h d : Fin q → ℕ)
    (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    (∑ o∈leadingClassSet T S U h d (g:=g) (n:=n), (T.cut o.val).volumeProduct G x)=
      ∑ root∈leadingCandidates S U h, rootCuspKernel P G S U d (parentGenus root g) n x := by
  rw [actual_leading_class_sum_eq_kernel T S U h d hS hU hlarge x hx]
  exact leading_kernel_candidate_sum P G S hS U hU h d hCover g n (by omega) x

/-- EXACT actual WP leading scalar expectation, now with a fixed finite
ORIGINAL root candidate sum and every original edge/Jacobian retained. -/
theorem actual_leading_candidate_probability
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T) {g n r q : ℕ}
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (hU : U.Nonempty)
    (h d : Fin q → ℕ)
    (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g)
    (hn : 1 ≤ n) (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, leadingStatistic T S U h d F X ∂wpProbability G g n)=
      ∫⁻ x : Fin r → ℝ in {x | ∀ e, 0≤x e},
        F x*ENNReal.ofReal ((∑ root∈leadingCandidates S U h,
          rootCuspKernel P G S U d (parentGenus root g) n x)/cuspVolume G g n)*∏ e, ENNReal.ofReal (x e) := by
  rw [actual_leading_probability_kernel T MI S hS U hU h d hlarge hn hCover F hF]
  apply lintegral_congr
  intro x
  rw [leading_kernel_candidate_sum P G S hS U hU h d hCover g n (by omega) x]

end WP.V5.Stage1.LeadingCandidates
