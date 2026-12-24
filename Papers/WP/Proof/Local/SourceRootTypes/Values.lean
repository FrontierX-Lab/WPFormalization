import Papers.WP.Proof.Local.SourceRootTypes.Types

/-! Literal bounded (h0,a,k) source expansion, retaining ALL pattern
matches and the exact inverse slot factorial. No numerical WP field occurs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped Classical BigOperators
namespace WP.V5.RootType
open WP.External WP.V5.Local.CutSlot WP.V5.CutSupport
variable {n r:ℕ}(D:MulticurveCutData n r)(g:ℕ)
 (hConnected:D.ConnectedWithin Finset.univ)
 (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
 (st:∀v,WP.Stable (D.genus v) (D.boundaryCount v))

/-- Every original bounded genus/cusp/slot index, then every actual root,
source pattern and complete matching; impossible indices have empty fibres. -/
def rootTypeExpandedValue (M:ℕ)(w:Fin D.components→ℝ) : ℝ :=
 ∑k:Fin (M+3),(k.val.factorial:ℝ)⁻¹*
   ∑h:Fin (M+3),∑a:Fin (M+3),∑c:Fin D.components,
     if D.genus c=h.val ∧cuspCount D c=a.val ∧2*h.val+a.val+k.val≤M+2 then
       patternRootValue D c g hEuler st k.val (w c) else 0

include hConnected in
/-- A TRUE whole bounded source index identity for arbitrary signed root
weights. Its 1/k! is the actual full-matching factorial, not a model field. -/
theorem rootTypeExpandedValue_eq (M:ℕ)(hLarge:M+2<g)(w:Fin D.components→ℝ) :
 rootTypeExpandedValue D g hEuler st M w=
   ∑c:Fin D.components,if legitimateRoot D M c then w c else 0 := by
 unfold rootTypeExpandedValue
 simp_rw [actual_root_type_partition]
 simp_rw [Finset.mul_sum]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro c _hc
 have h:(∑k:Fin (M+3),(k.val.factorial:ℝ)⁻¹*
       (if 2*D.genus c+cuspCount D c+k.val≤M+2 then
         patternRootValue D c g hEuler st k.val (w c) else 0))=
     boundedRootPatternValue D c g hEuler st M (w c):=by
   unfold boundedRootPatternValue
   apply Finset.sum_congr rfl
   intro k _hk
   rw [sourceBudgetValue_eq]
   simp only [mul_ite,mul_zero]
 rw [h]
 exact boundedRootPatternValue_eq D c g hConnected hEuler st M hLarge (w c)

end WP.V5.RootType
