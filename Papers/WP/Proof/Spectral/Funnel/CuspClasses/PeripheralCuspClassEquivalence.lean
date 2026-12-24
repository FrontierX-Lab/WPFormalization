import Papers.WP.Proof.Spectral.Funnel.CuspClasses.SLParabolicCompatibility

/-! A genuine complete peripheral catalogue gives an equivalence with the
EXISTING actual small-horoball cusp-region classes, not a second integer label. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Spectral.ActualCuspCountProof
open Set WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.Geometry.HyperbolicCusps

variable (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group) {n : ℕ}
    (P : PeripheralSystem Gamma n)

def peripheralLift (j : Fin n) : l.group := l.equivalence.symm (P.generator j)

@[simp] lemma peripheralLift_project (j : Fin n) :
    l.equivalence (peripheralLift Gamma l P j)=P.generator j :=
  l.equivalence.apply_symm_apply _

lemma peripheralLift_primitive (j : Fin n) :
    peripheralLift Gamma l P j≠1 ∧
      ∀ b : l.group, ∀ m : ℕ, 2 ≤ m → b^m ≠ peripheralLift Gamma l P j := by
  constructor
  · intro h
    apply (P.primitive j).1
    simpa only [map_one,peripheralLift_project] using congrArg l.equivalence h
  · intro b m hm he
    apply (P.primitive j).2 (l.equivalence b) m hm
    simpa only [map_pow,peripheralLift_project] using congrArg l.equivalence he

variable [IsCancelSMul l.group ℍ]

def peripheralPrimitive (j : Fin n) : primitiveParabolics l.group :=
  ⟨peripheralLift Gamma l P j,(peripheralLift_primitive Gamma l P j).1,
    (lift_parabolic_iff_trace Gamma l _ (peripheralLift_primitive Gamma l P j).1).mp
      (by rw [peripheralLift_project];exact P.parabolic j),
    (peripheralLift_primitive Gamma l P j).2⟩

def peripheralCuspClass (j : Fin n) : ParabolicCuspClass l.group :=
  Quotient.mk _ (peripheralPrimitive Gamma l P j)

variable [DiscreteTopology l.group]

lemma peripheralCuspClass_injective : Function.Injective (peripheralCuspClass Gamma l P) := by
  intro i j he
  by_contra hij
  apply P.distinct i j hij
  obtain ⟨b,hb|hb⟩ := (parabolicCuspClass_eq_iff l.group
    (peripheralPrimitive Gamma l P i) (peripheralPrimitive Gamma l P j)).mp he
  · refine ⟨l.equivalence b,Or.inl ?_⟩
    have h := congrArg l.equivalence hb
    change l.equivalence (peripheralLift Gamma l P j)=
      l.equivalence (b*peripheralLift Gamma l P i*b⁻¹) at h
    simpa only [map_mul,map_inv,peripheralLift_project] using h
  · refine ⟨l.equivalence b,Or.inr ?_⟩
    have h := congrArg l.equivalence hb
    change l.equivalence (peripheralLift Gamma l P j)=
      l.equivalence (b*(peripheralLift Gamma l P i)⁻¹*b⁻¹) at h
    simpa only [map_mul,map_inv,peripheralLift_project] using h

lemma peripheralCuspClass_surjective : Function.Surjective (peripheralCuspClass Gamma l P) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro a
  have hpar : IsParabolicPSL (l.equivalence a.val : PSL2) :=
    (lift_parabolic_iff_trace Gamma l a.val a.property.1).mpr a.property.2.1
  obtain ⟨j,b,k,_hk,he⟩ := (P.complete (l.equivalence a.val)).mp hpar
  let bl := l.equivalence.symm b
  let gen := peripheralLift Gamma l P j
  have ha : a.val=bl*gen^k*bl⁻¹ := by
    apply l.equivalence.injective
    simpa only [map_mul,map_inv,map_zpow,gen,bl,MulEquiv.apply_symm_apply,
      peripheralLift_project] using he
  have hroot : a.val=(bl*gen*bl⁻¹)^k := by
    calc
      a.val=bl*gen^k*bl⁻¹ := ha
      _=(bl*gen*bl⁻¹)^k := map_zpow (MulAut.conj bl) gen k
  rcases primitive_zpow_exponent (bl*gen*bl⁻¹) a.val a.property.1 a.property.2.2 k hroot with hk|hk
  · refine ⟨j,?_⟩
    apply (parabolicCuspClass_eq_iff l.group (peripheralPrimitive Gamma l P j) a).mpr
    refine ⟨bl,Or.inl ?_⟩
    change a.val=bl*gen*bl⁻¹
    simpa only [hk,zpow_one] using ha
  · refine ⟨j,?_⟩
    apply (parabolicCuspClass_eq_iff l.group (peripheralPrimitive Gamma l P j) a).mpr
    refine ⟨bl,Or.inr ?_⟩
    change a.val=bl*gen⁻¹*bl⁻¹
    simpa only [hk,zpow_neg_one] using ha

def peripheralCuspClassEquiv : Fin n≃ParabolicCuspClass l.group :=
  Equiv.ofBijective (peripheralCuspClass Gamma l P)
    ⟨peripheralCuspClass_injective Gamma l P,peripheralCuspClass_surjective Gamma l P⟩

include P in
theorem actual_cuspClass_card : Nat.card (ParabolicCuspClass l.group)=n := by
  rw [←Nat.card_congr (peripheralCuspClassEquiv Gamma l P)]
  exact Nat.card_fin n

end WP.V5.Spectral.ActualCuspCountProof
