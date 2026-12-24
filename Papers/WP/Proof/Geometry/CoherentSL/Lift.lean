import Papers.WP.Proof.External.CoherentFuchsianLift
import Papers.WP.Proof.Local.Joint.CanonicalDeck
import Papers.WP.Proof.Local.T0.PSLFreeActionOrdinaryTorsion
import Mathlib.Algebra.Group.Subgroup.Ker

noncomputable section
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local Set

lemma lifting_hom_injective (Γ : Subgroup PSL2) (σ : Γ →* SL(2, ℝ))
    (hσ : ∀ a : Γ, (QuotientGroup.mk (σ a) : PSL2) = (a : PSL2)) :
    Function.Injective σ := by
  intro a b he
  apply Subtype.ext
  rw [←hσ a,←hσ b,he]

/-- The subgroup is the actual range of a coherent homomorphism, rather than
the full SL preimage. Its group equivalence and projection law are proved. -/
def liftFromHom (Γ : Subgroup PSL2) (σ : Γ →* SL(2, ℝ))
    (hσ : ∀ a : Γ, (QuotientGroup.mk (σ a) : PSL2) = (a : PSL2)) : SL2Lift Γ where
  group := σ.range
  equivalence := (MonoidHom.ofInjective (lifting_hom_injective Γ σ hσ)).symm
  projects a := by
    have h := hσ ((MonoidHom.ofInjective (lifting_hom_injective Γ σ hσ)).symm a)
    rw [MonoidHom.apply_ofInjective_symm] at h
    exact h

/-- A conjugate subgroup inherits a lift from the given coherent lift. -/
theorem nonempty_conjugate_lift (Γ Δ : Subgroup PSL2) (g : PSL2)
    (h : Γ.map (MulAut.conj g).toMonoidHom = Δ) (l : SL2Lift Γ) :
    Nonempty (SL2Lift Δ) := by
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective g
  let e := ((MulAut.conj g).subgroupMap Γ).trans (MulEquiv.subgroupCongr h)
  let σ := (MulAut.conj A).toMonoidHom.comp (l.group.subtype.comp
    (l.equivalence.symm.toMonoidHom.comp e.symm.toMonoidHom))
  refine ⟨liftFromHom Δ σ ?_⟩
  intro b
  let a := l.equivalence.symm (e.symm b)
  change (QuotientGroup.mk (A * (a : SL(2, ℝ)) * A⁻¹) : PSL2) = (b : PSL2)
  have ha : (l.equivalence a : PSL2) = (e.symm b : PSL2) :=
    congrArg Subtype.val (l.equivalence.apply_symm_apply (e.symm b))
  have hb : (e (e.symm b) : PSL2) = g * (e.symm b : PSL2) * g⁻¹ := rfl
  rw [e.apply_symm_apply] at hb
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hA, l.projects, ha]
  exact hb.symm

/-- Existence chooses only the independently classical coherent homomorphism;
all three original SL2Lift fields are supplied by the proved range constructor. -/
def classicalLift (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ) : SL2Lift Γ :=
  liftFromHom Γ (Classical.exists_real_lifting_hom Γ hTF).choose
    (Classical.exists_real_lifting_hom Γ hTF).choose_spec

lemma lift_action (Γ : Subgroup PSL2) (l : SL2Lift Γ) (a : l.group) (z : ℍ) :
    (l.equivalence a : PSL2) • z = (a : SL(2, ℝ)) • z := by
  rw [←l.projects a]
  rfl

/-- The chosen coherent subgroup is discrete because its actual projection
into the original discrete PSL group is continuous and injective. -/
theorem lift_discrete (Γ : Subgroup PSL2) [DiscreteTopology Γ] (l : SL2Lift Γ) :
    DiscreteTopology l.group := by
  have hc : Continuous l.equivalence := by
    apply Continuous.subtype_mk
    have he : (fun a : l.group => (l.equivalence a : PSL2)) =
        (fun a : l.group => (QuotientGroup.mk (a : SL(2, ℝ)) : PSL2)) :=
      funext fun a => (l.projects a).symm
    change Continuous (fun a : l.group => (l.equivalence a : PSL2))
    rw [he]
    exact QuotientGroup.continuous_mk.comp continuous_subtype_val
  have he : l.equivalence ⁻¹' ({1} : Set Γ) = ({1} : Set l.group) := by
    ext a
    simp
  have ho := (isOpen_discrete ({1} : Set Γ)).preimage hc
  rw [he] at ho
  exact discreteTopology_of_isOpen_singleton_one ho

/-- Freeness follows from the SAME native effective action. It is never
asserted for the full SL inverse image, which contains -I. -/
theorem lift_free (Γ : Subgroup PSL2) [IsCancelSMul Γ ℍ] (l : SL2Lift Γ) :
    IsCancelSMul l.group ℍ := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro a z hz
  apply l.equivalence.injective
  rw [map_one]
  apply IsCancelSMul.eq_one_of_smul (g := l.equivalence a) (x := z)
  change (l.equivalence a : PSL2) • z = z
  rw [lift_action]
  exact hz

/-- Ordinary torsion-freeness, as stated in the source interface, already
suffices for the native action. No stronger noncommutative power-map property
is used. -/
theorem native_free_of_torsionFree (Γ : Subgroup PSL2) [DiscreteTopology Γ]
    (hTF : TorsionFree Γ) : IsCancelSMul Γ ℍ := by
  apply WP.V5.RootedHolonomy.isCancelSMul_of_discrete_no_finite_order Γ
  intro a ha
  obtain ⟨m,hm,he⟩ := ha.exists_pow_eq_one
  exact hTF a m hm he

/-- The chosen classical lift has a genuinely proved free action. -/
theorem classicalLift_free (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ) :
    IsCancelSMul (classicalLift Γ hTF).group ℍ := by
  let := native_free_of_torsionFree Γ hTF
  exact lift_free Γ (classicalLift Γ hTF)

/-- Its discreteness is genuinely proved as well. -/
theorem classicalLift_discrete (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ) :
    DiscreteTopology (classicalLift Γ hTF).group := lift_discrete Γ (classicalLift Γ hTF)

end WP.V5.Stage1.CoherentLift
