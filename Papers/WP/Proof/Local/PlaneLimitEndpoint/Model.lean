import Papers.WP.Proof.Local.PlaneLimitEndpoint.Cap
import Papers.WP.Proof.Combinatorics.LeadingLimit.Model

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Local.PlaneEndpoint
open Set Filter WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.LeadingCompact
open WP.V5.Stage1.ProfileNonleading WP.V5.Stage1.RootedLeading
open WP.V5.Stage1.CarrierCut WP.V5.Stage1.LeadingLimit
open WP.V5.Stage1.RootedGenus
open WP.V5.Stage1.ProfilePower WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.ActualBoundaryGraph
variable {r q:ℕ}

/-- The original leading candidate conditions determine the number of
actual exterior caps for one selected root. No tree-count input is added. -/
theorem one_root_candidate_caps (S:CutSkeleton r q)(hS:S.Connected)
    (v:Fin q)(h:Fin q→ℕ)
    (hCover:∀e:Fin r,S.edgeVertex (e,0)∈({v}:Finset (Fin q)) ∨
      S.edgeVertex (e,1)∈({v}:Finset (Fin q)))
    (root:Fin q)(hr:root∈leadingCandidates S {v} h):
    (capVertices {v} root).card+1=S.degree v := by
  have hv:({v}:Finset (Fin q)).Nonempty:=Finset.singleton_nonempty v
  have hL:OriginalLeading S {v} h (parentGenus root 1):=(Finset.mem_filter.mp hr).2.2
  have hcomp:=original_leading_components S hS {v} hv h (parentGenus root 1) hCover hL
  have hslots:=carrierSlots_eq_edges_add_internal S.emptyCuspData {v} hCover
  have hdeg:carrierSlots S.emptyCuspData {v}=S.degree v:=by
    rw [carrierSlots_eq_sum,Finset.sum_singleton]
    simp only [slotCount,CutSkeleton.degree,CutGraphData.degree,Fintype.card_subtype]
  rw [hL.2.2.2.1,Nat.add_zero,hdeg] at hslots
  have hrout:root∈(Finset.univ\{v}:Finset (Fin q)):=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,candidate_outside S {v} h root hr⟩
  have hc:=Finset.card_erase_add_one hrout
  have hu:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({v}:Finset (Fin q)))
  simp only [Finset.card_singleton,Finset.card_univ,Fintype.card_fin] at hu
  change (capVertices {v} root).card+1=(Finset.univ\{v}).card at hc
  omega

/-- A stable actual selected planar root cannot leave an uncancelled x^-1:
its original candidate has enough genuine caps. -/
theorem one_root_candidate_exponent (S:CutSkeleton r q)(hS:S.Connected)
    (v:Fin q)(h:Fin q→ℕ)(a:ℕ)(hst:WP.Stable (h v) (a+S.degree v))
    (hCover:∀e:Fin r,S.edgeVertex (e,0)∈({v}:Finset (Fin q)) ∨
      S.edgeVertex (e,1)∈({v}:Finset (Fin q)))
    (root:Fin q)(hr:root∈leadingCandidates S {v} h):
    1≤a+2*(capVertices {v} root).card := by
  have hz:= (Finset.mem_filter.mp hr).2.2.1
  simp only [Finset.sum_singleton] at hz
  have hc:=one_root_candidate_caps S hS v h hCover root hr
  unfold WP.Stable at hst
  omega

/-- A genuinely quadratic cap cancels the sole possible inverse saddle
power. The nonnegative total exponent is obtained from the candidate graph. -/
lemma cap_zpow_cancellation (a b:ℕ)(C K x:ℝ)(hC:0≤C)
    (hx:0<x)(hx1:x≤1)(hK:0≤K)(hB:K≤C^b*x^(2*b))
    (hexp:1≤a+2*b):
    0≤x^((a:ℤ)-1)*K ∧ x^((a:ℤ)-1)*K≤C^b := by
  refine ⟨mul_nonneg (zpow_pos hx _).le hK,?_⟩
  have hz:0≤(a:ℤ)-1+((2*b:ℕ):ℤ):=by omega
  calc
    _≤x^((a:ℤ)-1)*(C^b*x^(2*b)):=mul_le_mul_of_nonneg_left hB (zpow_pos hx _).le
    _=C^b*x^((a:ℤ)-1+((2*b:ℕ):ℤ)):=by
      rw [zpow_add₀ hx.ne',zpow_natCast]
      ring
    _≤C^b*1:=mul_le_mul_of_nonneg_left (zpow_le_one₀ hx hx1 hz) (pow_nonneg hC b)
    _=C^b:=mul_one _

/-- The SAME one-root fixed model is bounded down to density zero. The
constant precedes λ, the entire original physical box, and all candidates.
The bound proves cancellation rather than assuming a compact saddle away
from zero. It does not assert the separate exact P-prefactor collapse. -/
theorem one_root_fixed_model_bounded (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (S:CutSkeleton r q)(hS:S.Connected)(v:Fin q)(h d:Fin q→ℕ)
    (hst:WP.Stable (h v) (S.degree v+d v))
    (hCover:∀e:Fin r,S.edgeVertex (e,0)∈({v}:Finset (Fin q)) ∨
      S.edgeVertex (e,1)∈({v}:Finset (Fin q)))
    (L0:ℝ)(hL0:0≤L0):
    ∃B:ℝ,0<B ∧∀lam:ℝ,0<lam→XR (densityY lam)≤1→
      ∀x:Fin r→ℝ,(∀e,x e∈Icc (0:ℝ) L0)→
        |fixedModel P G S {v} h d lam x|≤B := by
  obtain ⟨C,hC,hcap⟩:=actual_cap_product_quadratic_bound P G L0
  obtain ⟨D,hD,hprofile⟩:=WP.boundaryFactor_uniform_compact_bound L0
  let Q:ℝ:=(2*Real.pi^2)^(-(r:ℤ))/((d v).factorial:ℝ)
  let R:ℝ:=rootBoxConstant P G S {v} h d L0+1
  let Z:ℝ:=∑root∈leadingCandidates S {v} h,C^(capVertices {v} root).card
  have hQ:0<Q:=by dsimp only [Q];positivity
  have hR:0<R:=by dsimp only [R];linarith [rootBoxConstant_nonneg P G S {v} h d L0]
  have hZ:0≤Z:=Finset.sum_nonneg (fun root _=>pow_nonneg hC.le _)
  refine ⟨Q*R*D*(Z+1),by positivity,?_⟩
  intro lam hlam hx1 x hbox
  have hxp:0<XR (densityY lam):=by
    have hh:=(WP.Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1.1
    simpa only [show 2*(lam/2)=lam by ring] using hh
  have hxc:XR (densityY lam)<xCritical:=by
    have hh:=(WP.Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1.2
    simpa only [show 2*(lam/2)=lam by ring] using hh
  have hY:densityY lam∈Icc (0:ℝ) y₀:=by
    have hh:=(WP.Analysis.densityY_spec lam hlam.le).1
    exact ⟨hh.1,hh.2.le⟩
  have hRoot:∀i∈({v}:Finset (Fin q)),WP.Stable (h i) (S.degree i+d i):=by
    intro i hi
    simpa only [Finset.mem_singleton.mp hi] using hst
  have hvol:=actual_rootVolumeProduct_box P G S {v} h d hRoot L0 hL0 x hbox
  have hvolR:rootVolumeProduct P G S {v} h d x≤R:=by dsimp only [R];linarith [hvol.2]
  have hcand:∀root∈leadingCandidates S {v} h,
      |fixedAmplitude P G S {v} h d root lam x*
        capProductValue P G (capVertices {v} root).card (capDegrees S {v} root)
          (capLengths S {v} root x) (XR (densityY lam))|≤
      C^(capVertices {v} root).card*Q*R*D := by
    intro root hr
    have hdroot:=candidate_root_degree S hS {v} (Finset.singleton_nonempty _) h hCover root hr
    simp only [Finset.card_singleton] at hdroot
    have hd:=candidate_cap_degrees_one S hS {v} (Finset.singleton_nonempty _) h root hr
    have hLs:∀i t,capLengths S {v} root x i t∈Icc (0:ℝ) L0:=
      fun i t=>original_physical_lengths_box S L0 x hbox _ _
    have hK:=hcap _ _ hd _ hLs (XR (densityY lam)) ⟨hxp.le,hxc⟩
    have hexp:=one_root_candidate_exponent S hS v h (d v)
      (by simpa only [Nat.add_comm] using hst) hCover root hr
    have hz:=cap_zpow_cancellation (d v) _ C _ (XR (densityY lam)) hC.le hxp hx1 hK.1 hK.2 hexp
    have hpf:0≤∏i,boundaryFactor (densityY lam) (physicalLengths S x root i):=
      Finset.prod_nonneg (fun i _=>(boundaryFactor_pos _ _).le)
    have hpfD:(∏i,boundaryFactor (densityY lam) (physicalLengths S x root i))≤D:=by
      calc
        _≤∏_i:Fin (S.degree root),D:=Finset.prod_le_prod₀
          (fun i _=>(boundaryFactor_pos _ _).le)
          (fun i _=>hprofile _ hY _ (original_physical_lengths_box S L0 x hbox root i))
        _=D:=by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,hdroot,pow_one]
    have he:fixedAmplitude P G S {v} h d root lam x*
        capProductValue P G (capVertices {v} root).card (capDegrees S {v} root)
          (capLengths S {v} root x) (XR (densityY lam))=
      (XR (densityY lam)^((d v:ℤ)-1)*
        capProductValue P G (capVertices {v} root).card (capDegrees S {v} root)
          (capLengths S {v} root x) (XR (densityY lam)))*Q*
        rootVolumeProduct P G S {v} h d x*
          (∏i,boundaryFactor (densityY lam) (physicalLengths S x root i)):=by
      unfold fixedAmplitude Q
      rw [Finset.sum_singleton,Finset.prod_singleton]
      have hdi:(S.degree root:ℤ)=1:=by exact_mod_cast hdroot
      rw [hdi]
      ring
    rw [he,abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hz.1 hQ.le) hvol.1) hpf)]
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_right hz.2 hQ.le) hvolR hvol.1
        (mul_nonneg (pow_nonneg hC.le _) hQ.le)) hpfD hpf (by positivity)
  calc
    _≤∑root∈leadingCandidates S {v} h,|fixedAmplitude P G S {v} h d root lam x*
        capProductValue P G (capVertices {v} root).card (capDegrees S {v} root)
          (capLengths S {v} root x) (XR (densityY lam))|:=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑root∈leadingCandidates S {v} h,C^(capVertices {v} root).card*Q*R*D:=
      Finset.sum_le_sum hcand
    _=Q*R*D*Z:=by dsimp only [Z];rw [Finset.mul_sum];congr 1;funext root;ring
    _≤Q*R*D*(Z+1):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end WP.V5.Local.PlaneEndpoint
