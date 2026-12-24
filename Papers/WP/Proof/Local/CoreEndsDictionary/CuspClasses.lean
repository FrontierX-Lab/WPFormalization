import Papers.WP.Proof.Local.CoreEndsDictionary.PeripheralLift
import Papers.WP.Proof.Local.T0.CyclicPrimitiveWindowBound

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreEndsDictionary
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.Geometry.HyperbolicCusps WP.V5.Local.CuspLabels
variable (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {n : ℕ} (Q : PeripheralSystem Gamma n)

lemma peripheralCuspClass_injective : Function.Injective (peripheralCuspClass Gamma l Q) := by
  intro i j he
  by_contra hne
  apply Q.distinct i j hne
  obtain ⟨b,hb | hb⟩ := (parabolicCuspClass_eq_iff l.group
    (peripheralPrimitive Gamma l Q i) (peripheralPrimitive Gamma l Q j)).mp he
  · refine ⟨l.equivalence b,Or.inl ?_⟩
    simpa only [map_mul,map_inv,peripheralPrimitive,peripheralLift,MulEquiv.apply_symm_apply] using
      congrArg l.equivalence hb
  · refine ⟨l.equivalence b,Or.inr ?_⟩
    simpa only [map_mul,map_inv,peripheralPrimitive,peripheralLift,MulEquiv.apply_symm_apply] using
      congrArg l.equivalence hb

lemma peripheralCuspClass_surjective : Function.Surjective (peripheralCuspClass Gamma l Q) := by
  intro c
  induction c using Quotient.ind with
  | _ a =>
    let p := l.equivalence a.val
    have hp : IsPrimitiveDeck Gamma p := (primitive_lift_iff Gamma l a.val).mpr ⟨a.property.1,a.property.2.2⟩
    have hpara : IsParabolicPSL (p : PSL2) :=
      (lift_parabolic_iff Gamma l a.val a.property.1).mpr a.property.2.1
    obtain ⟨i,d,m,_hm,he⟩ := (Q.complete p).mp hpara
    let root := d*(Q.generator i)*d⁻¹
    have hraw : WP.V5.RootedHolonomy.PrimitiveIn Gamma.val.group (p : PSL2) := by
      refine ⟨p.property,?_,?_⟩
      · intro h
        exact hp.1 (Subtype.ext h)
      · intro b hb k hk h
        exact hp.2 ⟨b,hb⟩ k hk (Subtype.ext h)
    have hcyc : (p : PSL2) ∈ Subgroup.zpowers (root : PSL2) := by
      apply Subgroup.mem_zpowers_iff.mpr
      refine ⟨m,?_⟩
      have hpow : root^m=p :=
        (map_zpow (MulAut.conj d) (Q.generator i) m).symm.trans he.symm
      exact congrArg (fun b : Deck Gamma => (b : PSL2)) hpow
    have hsign := WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse Gamma.val.group root.property hraw hcyc
    refine ⟨i,(parabolicCuspClass_eq_iff l.group (peripheralPrimitive Gamma l Q i) a).mpr ?_⟩
    refine ⟨l.equivalence.symm d,?_⟩
    rcases hsign with hh | hh
    · left
      apply l.equivalence.injective
      simpa only [p,root,peripheralPrimitive,peripheralLift,map_mul,map_inv,MulEquiv.apply_symm_apply] using
        (Subtype.ext hh : p=root)
    · right
      have heq : p=d*(Q.generator i)⁻¹*d⁻¹ := by
        apply Subtype.ext
        calc
          (p : PSL2) = (root : PSL2)⁻¹ := hh
          _ = ((d*(Q.generator i)⁻¹*d⁻¹ : Deck Gamma) : PSL2) := by
            dsimp only [root]
            push_cast
            group
      apply l.equivalence.injective
      simpa only [p,peripheralPrimitive,peripheralLift,map_mul,map_inv,MulEquiv.apply_symm_apply] using heq

/-- ALL native cusp classes correspond to the actual complete labelled PSL
peripheral system. Neither a sign convention nor numeric count is assumed. -/
def peripheralCuspEquiv : Fin n ≃ ParabolicCuspClass l.group :=
  Equiv.ofBijective (peripheralCuspClass Gamma l Q)
    ⟨peripheralCuspClass_injective Gamma l Q,peripheralCuspClass_surjective Gamma l Q⟩

include Q in
lemma cusp_count_eq : Nat.card (ParabolicCuspClass l.group)=n := by
  rw [←Nat.card_congr (peripheralCuspEquiv Gamma l Q)]
  simp

end WP.V5.Local.CoreEndsDictionary
