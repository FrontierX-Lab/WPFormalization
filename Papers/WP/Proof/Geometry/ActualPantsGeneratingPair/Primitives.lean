import Papers.WP.Proof.Geometry.ActualPantsGeneratingPair.Uniform
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveClasses

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PantsGeneratingPair
open Set WP.External.HyperbolicPacking WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial

lemma sourceHom_generating_word (w : ℝ) (n:ℕ) :
    sourceHom w ((FreeGroup.of true)^n*FreeGroup.of false)=generatingWord w n := by
  rw [map_mul,map_pow]
  unfold sourceHom
  rw [FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
  rfl

/-- An actual element of the SAME source subgroup, with its real free-word
witness rather than a separately declared group. -/
def wordElement (w : ℝ) (n:ℕ) : (sourceHom w).range :=
  ⟨generatingWord w n,⟨(FreeGroup.of true)^n*FreeGroup.of false,sourceHom_generating_word w n⟩⟩

lemma wordElement_not_proper_power (w:ℝ) (hw:2<w) (n:ℕ) :
    ∀b:(sourceHom w).range,∀m:ℕ,2 ≤ m → b^m≠wordElement w n := by
  intro b m hm he
  obtain ⟨x,hx⟩:=b.property
  apply (free_word_primitive n).2 x m hm
  apply sourceHom_injective w hw
  calc
    sourceHom w (x^m)=(b:SL(2,ℝ))^m := by rw [map_pow,hx]
    _=generatingWord w n:=congrArg Subtype.val he
    _=sourceHom w ((FreeGroup.of true)^n*FreeGroup.of false):=(sourceHom_generating_word w n).symm

variable (w:ℝ) (hw:2<w)

/-- A genuine original PrimitiveAxis object for A^nB, including actual unit
axis, primitive deck element, period, positivity and translation law. -/
def wordAxis (n:ℕ) (hn:1 ≤ n) : PrimitiveAxis (DeckGroup (sourceHom w).range) univ := by
  let _:=sourceSLGroup_discrete w hw
  let _:=sourceSLGroup_free w hw
  exact PrimitiveAxisBridge.primitiveAxis (sourceHom w).range (wordElement w n)
    (generating_word_hyperbolic w hw n hn) (wordElement_not_proper_power w hw n)

/-- The actual unoriented closed-geodesic class in the source quotient. -/
def wordClass (n:ℕ) (hn:1 ≤ n) : Classes.Primitive (sourceHom w).range := by
  let _:=sourceSLGroup_free w hw
  exact Classes.classOf _ (wordAxis w hw n hn)

lemma wordClass_length (n:ℕ) (hn:1 ≤ n) :
    let _:=sourceSLGroup_free w hw
    Classes.length _ (wordClass w hw n hn)=translationLength (generatingWord w n) :=
  by
  let _:=sourceSLGroup_free w hw
  exact Classes.length_classOf _ (wordAxis w hw n hn)

lemma wordClass_trace (n:ℕ) (hn:1 ≤ n) :
    let _:=sourceSLGroup_discrete w hw
    let _:=sourceSLGroup_free w hw
    Classes.trace _ (wordClass w hw n hn)=OrbitSurface.projection (sourceHom w).range ''
      range (Axial.Classification.hyperbolicAxis (generatingWord w n) (generating_word_hyperbolic w hw n hn)) :=
  by
  let _:=sourceSLGroup_discrete w hw
  let _:=sourceSLGroup_free w hw
  exact Classes.trace_classOf _ (wordAxis w hw n hn)

lemma wordAxis_deck (n:ℕ) (hn:1 ≤ n) :
    let _:=sourceSLGroup_free w hw
    (wordAxis w hw n hn).deck=deckEquiv (sourceHom w).range (wordElement w n) := rfl

/-- Distinct original UNORIENTED primitive classes, retaining reversal
and all conjugators in the complete actual source group. -/
lemma wordClass_ne (n m:ℕ) (hn:1 ≤ n) (hm:1 ≤ m) (hne:n≠m) :
    wordClass w hw n hn≠wordClass w hw m hm := by
  let _:=sourceSLGroup_discrete w hw
  let _:=sourceSLGroup_free w hw
  intro he
  have hrel:=(Classes.class_eq_iff (sourceHom w).range (wordAxis w hw n hn) (wordAxis w hw m hm)).mp he
  obtain ⟨c,hc|hc⟩:=conjugateOrInverse_pullback (sourceHom w).range hrel
  all_goals
    rw [wordAxis_deck,wordAxis_deck,MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply] at hc
    have hSL:=congrArg Subtype.val hc
    simp only [Subgroup.coe_mul,Subgroup.coe_inv] at hSL
    have hPSL:=congrArg (QuotientGroup.mk' (Subgroup.center SL(2,ℝ))) hSL
    simp only [map_mul,map_inv] at hPSL
    apply actual_words_not_unoriented_conjugate w hw m n hne.symm
    refine ⟨parabolicLiftEquivalence w hw c,?_⟩
  · left
    simpa only [wordElement,QuotientGroup.mk'_apply,parabolicLiftEquivalence_projects w hw c] using hPSL
  · right
    simpa only [wordElement,QuotientGroup.mk'_apply,parabolicLiftEquivalence_projects w hw c] using hPSL

/-- Uniform physical periods for both ACTUAL primitive quotient classes.
The constant is chosen once before every waist in the original window. -/
theorem compact_actual_primitive_period_budget (d S:ℝ) :
    ∃C:ℝ,0<C ∧ ∀s∈Icc d S,∀hs:0<s,
      let _:=sourceSLGroup_free (2*Real.cosh (s/4)) (source_waist_parameter_gt_two s hs)

      Classes.length _ (wordClass (2*Real.cosh (s/4)) (source_waist_parameter_gt_two s hs) 2 (by norm_num))≤C ∧
      Classes.length _ (wordClass (2*Real.cosh (s/4)) (source_waist_parameter_gt_two s hs) 3 (by norm_num))≤C := by
  obtain ⟨C,hC,hbound⟩:=compact_generating_pair_budget d S
  refine ⟨C,hC,?_⟩
  intro s hs hspos
  let _:=sourceSLGroup_free (2*Real.cosh (s/4)) (source_waist_parameter_gt_two s hspos)
  rw [wordClass_length,wordClass_length]
  exact ⟨(hbound s hs 2 (Or.inl rfl)).2,(hbound s hs 3 (Or.inr rfl)).2⟩

end WP.V5.Stage1.PantsGeneratingPair
