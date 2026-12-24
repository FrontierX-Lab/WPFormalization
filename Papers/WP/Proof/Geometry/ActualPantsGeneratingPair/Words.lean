import Papers.WP.Proof.Spectral.Funnel.Cuffs.ActualCuffPrimitivity
import Papers.WP.Proof.Spectral.Funnel.Word.FunnelIntegerPowers

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PantsGeneratingPair
open Set WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.FunnelCuffProof WP.V5.Local WP.V5.Local.Representation

/-- The literal hyperbolic candidate A^n B in the SAME source matrices. -/
def generatingWord (w : ℝ) (n : ℕ) : SL(2,ℝ):=parabolicA w^n*parabolicB w

lemma pair_recovers_first {G : Type*} [Group G] (a b : G) :
    (a^3*b)*(a^2*b)⁻¹=a := by group

lemma pair_recovers_second {G : Type*} [Group G] (a b : G) :
    a⁻¹^2*(a^2*b)=b := by group

/-- Both original generators are genuinely recovered. This is equality
of the complete subgroup, not merely containment of the chosen words. -/
lemma pair_generates {G : Type*} [Group G] (a b : G) :
    Subgroup.closure ({a^2*b,a^3*b}:Set G)=Subgroup.closure ({a,b}:Set G) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    have ha : a∈Subgroup.closure ({a,b}:Set G):=Subgroup.subset_closure (Or.inl rfl)
    have hb : b∈Subgroup.closure ({a,b}:Set G):=Subgroup.subset_closure (Or.inr rfl)
    rcases hx with rfl|rfl
    · exact Subgroup.mul_mem _ (Subgroup.pow_mem _ ha 2) hb
    · exact Subgroup.mul_mem _ (Subgroup.pow_mem _ ha 3) hb
  · apply (Subgroup.closure_le _).mpr
    have h2 : a^2*b∈Subgroup.closure ({a^2*b,a^3*b}:Set G):=Subgroup.subset_closure (Or.inl rfl)
    have h3 : a^3*b∈Subgroup.closure ({a^2*b,a^3*b}:Set G):=Subgroup.subset_closure (Or.inr rfl)
    have ha : a∈Subgroup.closure ({a^2*b,a^3*b}:Set G) := by
      have hm:=Subgroup.mul_mem _ h3 (Subgroup.inv_mem _ h2)
      simpa only [pair_recovers_first] using hm
    intro x hx
    rcases hx with hx|hx
    · rw [hx]
      exact ha
    · rw [hx]
      change b∈Subgroup.closure ({a^2*b,a^3*b}:Set G)
      have hm:=Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.inv_mem _ ha) 2) h2
      simpa only [pair_recovers_second] using hm

lemma free_word_primitive (n : ℕ) :
    (FreeGroup.of true)^n*FreeGroup.of false≠1 ∧
      ∀(b:FreeGroup Bool)(m:ℕ),2 ≤ m → b^m≠(FreeGroup.of true)^n*FreeGroup.of false := by
  apply unit_exponent_primitive (exponentSum false)
  unfold exponentSum
  rw [map_mul,map_pow,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,toAdd_mul,toAdd_pow]
  norm_num

/-- Actual ambient primitivity in the complete effective source group,
proved by the B exponent one. No geometric filling property is assumed. -/
theorem actual_generating_word_primitive (w : ℝ) (hw : 2<w) (n : ℕ) :
    IsPrimitiveIn (parabolicSurfaceGroup w hw).val.group
      (QuotientGroup.mk (generatingWord w n):PSL2) := by
  have h:=primitive_effective_image (sourcePSLHom w) (sourcePSLHom_injective w hw)
    ((FreeGroup.of true)^n*FreeGroup.of false) (free_word_primitive n)
  rw [map_mul,map_pow,sourcePSLHom_of,sourcePSLHom_of] at h
  exact h

lemma actual_generating_pair_group (w : ℝ) :
    Subgroup.closure ({generatingWord w 2,generatingWord w 3}:Set SL(2,ℝ))=
      (sourceHom w).range := by
  rw [sourceHom_range]
  exact pair_generates (parabolicA w) (parabolicB w)

lemma free_word_exponents (n : ℕ) :
    (exponentSum true ((FreeGroup.of true)^n*FreeGroup.of false)).toAdd=(n:ℤ) ∧
    (exponentSum false ((FreeGroup.of true)^n*FreeGroup.of false)).toAdd=1 := by
  constructor
  all_goals unfold exponentSum
  all_goals rw [map_mul,map_pow,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,toAdd_mul,toAdd_pow]
  all_goals norm_num

lemma free_words_not_unoriented_conjugate (n m : ℕ) (hne:n≠m) (c:FreeGroup Bool) :
    ¬((FreeGroup.of true)^n*FreeGroup.of false=c*((FreeGroup.of true)^m*FreeGroup.of false)*c⁻¹ ∨
      (FreeGroup.of true)^n*FreeGroup.of false=c*((FreeGroup.of true)^m*FreeGroup.of false)⁻¹*c⁻¹) := by
  rintro (he|he)
  · have h:=congrArg (fun x=>(exponentSum true x).toAdd) he
    unfold exponentSum at h
    simp [map_mul,map_inv,map_pow,FreeGroup.lift_apply_of] at h
    exact hne (by omega)
  · have h:=congrArg (fun x=>(exponentSum false x).toAdd) he
    unfold exponentSum at h
    simp [map_mul,map_inv,map_pow,FreeGroup.lift_apply_of] at h

lemma sourcePSLHom_generating_word (w : ℝ) (n:ℕ) :
    sourcePSLHom w ((FreeGroup.of true)^n*FreeGroup.of false)=
      (QuotientGroup.mk (generatingWord w n):PSL2) := by
  rw [map_mul,map_pow,sourcePSLHom_of,sourcePSLHom_of]
  rfl

/-- Distinctness is at the original unoriented conjugacy-class level,
including reversal. It is not inferred from different word labels. -/
theorem actual_words_not_unoriented_conjugate (w:ℝ) (hw:2<w) (n m:ℕ) (hne:n≠m) :
    ¬∃c:(parabolicSurfaceGroup w hw).val.group,
      (QuotientGroup.mk (generatingWord w n):PSL2)=
        (c:PSL2)*(QuotientGroup.mk (generatingWord w m):PSL2)*(c:PSL2)⁻¹ ∨
      (QuotientGroup.mk (generatingWord w n):PSL2)=
        (c:PSL2)*(QuotientGroup.mk (generatingWord w m):PSL2)⁻¹*(c:PSL2)⁻¹ := by
  rintro ⟨c,h⟩
  obtain ⟨x,hx⟩:=c.property
  apply free_words_not_unoriented_conjugate n m hne x
  have hn':=sourcePSLHom_generating_word w n
  have hm':=sourcePSLHom_generating_word w m
  rcases h with he|he
  · left
    apply sourcePSLHom_injective w hw
    calc
      _=(c:PSL2)*(QuotientGroup.mk (generatingWord w m):PSL2)*(c:PSL2)⁻¹:=hn'.trans he
      _=sourcePSLHom w (x*((FreeGroup.of true)^m*FreeGroup.of false)*x⁻¹) := by
        rw [map_mul,map_mul,map_inv,hm',hx]
  · right
    apply sourcePSLHom_injective w hw
    calc
      _=(c:PSL2)*(QuotientGroup.mk (generatingWord w m):PSL2)⁻¹*(c:PSL2)⁻¹:=hn'.trans he
      _=sourcePSLHom w (x*((FreeGroup.of true)^m*FreeGroup.of false)⁻¹*x⁻¹) := by
        rw [map_mul,map_mul,map_inv,map_inv,hm',hx]

end WP.V5.Stage1.PantsGeneratingPair
