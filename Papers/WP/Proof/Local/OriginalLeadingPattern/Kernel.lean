import Papers.WP.Proof.Local.OriginalLeadingPattern.Candidates
import Papers.WP.Proof.Combinatorics.LeadingLimit.Model

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped Classical BigOperators
universe u v
namespace WP.V5.OriginalLeadingPattern
open Set WP.External WP.V5.Local WP.V5.SourceSlotRealization
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.LeadingCompact
open WP.V5.Stage1.ActualBoundaryGraph
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{k:ℕ}(p:SlotPattern k)

/-- Nonplanar roots, every self-pair and every nonsingleton exterior block
have EXACTLY zero fixed source model, by the actual candidate catalogue. -/
theorem original_fixed_model_zero (h a:ℕ)
 (hn:¬(h=0 ∧ p.pairs=∅ ∧ ∀b∈p.blocks,b.card=1))(lam:ℝ)
 (x:Fin (Fintype.card p.Edge)→ℝ):
 fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam x=0:=by
 unfold fixedModel
 apply Finset.sum_eq_zero
 intro v hv
 exact False.elim (hn (candidate_original_shape p h v hv))

/-- Leading-planar singleton blocks have ALL original outside vertices,
not an arbitrarily selected parent, in the literal fixed model sum. -/
theorem original_fixed_model_all_parents (hp:p.pairs=∅)(hb:∀b∈p.blocks,b.card=1)
 (a:ℕ)(lam:ℝ)(x:Fin (Fintype.card p.Edge)→ℝ):
 fixedModel P G (skeleton p) {root p} (fun _=>0) (fun _=>a) lam x=
 ∑v∈Finset.univ.erase (root p),
  fixedAmplitude P G (skeleton p) {root p} (fun _=>0) (fun _=>a) v lam x*
  capProductValue P G (capVertices {root p} v).card (capDegrees (skeleton p) {root p} v)
   (capLengths (skeleton p) {root p} v x) (WP.XR (WP.densityY lam)):=by
 unfold fixedModel
 rw [source_candidates_eq_outside p hp hb]

/-- The original complete fixed model retains only the actual planar
singleton pattern. This is a proved classification, not a leading-only
replacement for the finite-genus full kernel. -/
theorem original_fixed_model_shape_filter (h a:ℕ)(lam:ℝ)
 (x:Fin (Fintype.card p.Edge)→ℝ):
 fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam x=
 if h=0 ∧ p.pairs=∅ ∧ (∀b∈p.blocks,b.card=1) then
  fixedModel P G (skeleton p) {root p} (fun _=>0) (fun _=>a) lam x else 0:=by
 by_cases hs:h=0 ∧ p.pairs=∅ ∧ (∀b∈p.blocks,b.card=1)
 · rw [ite_eq_left hs,hs.1]
 · rw [ite_eq_right hs]
   exact original_fixed_model_zero p h a hs lam x

end WP.V5.OriginalLeadingPattern
