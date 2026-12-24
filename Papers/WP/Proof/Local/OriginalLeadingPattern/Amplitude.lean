import Papers.WP.Proof.Local.OriginalLeadingPattern.Rebase
import Papers.WP.Proof.Coefficients.V5CapFunctional.Planar
import Papers.WP.Proof.Combinatorics.LeadingLimit.Model

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators
namespace WP.V5.OriginalLeadingPattern
open Set WP.External WP.Critical WP.V5.Local WP.V5.SourceSlotRealization
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCompact
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.RootRegularity WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.RootFunctional WP.V5.Spectral
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{k:ℕ}(p:SlotPattern k)

/-- Exact source P prefactor on an actual original candidate, with the
SAME signed I_f. The denominator V_root is genuinely cancelled. -/
theorem actual_candidate_root_P_rebase (F:FibreFamily G)(a:ℕ)(st:WP.Stable 0 (a+k))
 (y:PositiveLengths (Fintype.card p.Edge))(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
 (v:Fin (Fintype.card (Vertex p)))(hv:v∈leadingCandidates (skeleton p) {root p} (fun _=>0))(lam:ℝ):
 (sourceWPIntegral F 0 a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
   wpVolume G 0 (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*
  fixedAmplitude P G (skeleton p) {root p} (fun _=>0) (fun _=>a) v lam y.val=
 (sourceWPIntegral F 0 a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
   (2*Real.pi^2)^(a+k-3))*
 ((WP.XR (WP.densityY lam))^((a:ℤ)-1)*
   (2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))*
 (∏i,WP.boundaryFactor (WP.densityY lam) (physicalLengths (skeleton p) y.val v i)):=by
 have hCover:∀e:Fin (Fintype.card p.Edge),
  (skeleton p).edgeVertex (e,0)∈({root p}:Finset _) ∨
   (skeleton p).edgeVertex (e,1)∈({root p}:Finset _):=by
    intro e
    obtain ⟨b,hb⟩:=skeleton_star p e
    fin_cases b
    · exact Or.inl (Finset.mem_singleton.mpr hb)
    · exact Or.inr (Finset.mem_singleton.mpr hb)
 have hd:=candidate_root_degree (skeleton p) (skeleton_connected p) {root p}
  (Finset.singleton_nonempty _) (fun _=>0) hCover v hv
 have hdi:((skeleton p).degree v:ℤ)=1:=by
  simp only [Finset.card_singleton] at hd
  exact_mod_cast hd
 have he:Fintype.card p.Edge=k:=by
  rw [source_edge_count]
  simp only [SlotPattern.selfPairs,candidate_pairs_empty p 0 v hv,Finset.card_empty,Nat.sub_zero]
 have hei:(Fintype.card p.Edge:ℤ)=k:=by exact_mod_cast he
 have hc:=original_root_volume_cancellation p F 0 a st y R hR j hj f
 simp only [WP.dimension] at hc
 unfold fixedAmplitude
 rw [Finset.sum_singleton,Finset.prod_singleton,hdi,hei]
 calc
  _=(((WP.XR (WP.densityY lam))^((a:ℤ)-1)*
      (2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))*
      ((sourceWPIntegral F 0 a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
       wpVolume G 0 (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*
       rootVolumeProduct P G (skeleton p) {root p} (fun _=>0) (fun _=>a) y.val))*
     (∏i,WP.boundaryFactor (WP.densityY lam) (physicalLengths (skeleton p) y.val v i)):=by ring
  _=_:=by rw [hc];ring

/-- Every actual candidate cap is the paper's literal planar K_x value,
with its genuine physical coordinate and no extra exterior factorial. -/
theorem actual_candidate_caps_planar
 (v:Fin (Fintype.card (Vertex p)))(hv:v∈leadingCandidates (skeleton p) {root p} (fun _=>0))
 (y:PositiveLengths (Fintype.card p.Edge))(lam:ℝ)(hlam:0<lam):
 capProductValue P G (capVertices {root p} v).card (capDegrees (skeleton p) {root p} v)
  (capLengths (skeleton p) {root p} v y.val) (WP.XR (WP.densityY lam))=
 ∏i,(WP.Task2.CoefficientsWindows.planarCapSeries P G
  (capLengths (skeleton p) {root p} v y.val i
   ⟨0,by rw [candidate_cap_degrees_one (skeleton p) (skeleton_connected p) {root p}
     (Finset.singleton_nonempty _) (fun _=>0) v hv i];omega⟩)
  (WP.XR (WP.densityY lam))).re:=by
 have hdeg:=candidate_cap_degrees_one (skeleton p) (skeleton_connected p) {root p}
  (Finset.singleton_nonempty _) (fun _=>0) v hv
 have hx:WP.XR (WP.densityY lam)∈Ico (0:ℝ) WP.xCritical:=by
  have hh:=(WP.Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1
  rw [show 2*(lam/2)=lam by ring] at hh
  exact ⟨hh.1.le,hh.2⟩
 apply WP.V5.Stage1.CapFunctional.actual_cap_product_is_planar P G _ _ hdeg _ _ _ hx
 intro i t
 exact (y.property _).le

end WP.V5.OriginalLeadingPattern
