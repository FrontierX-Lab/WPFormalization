import Papers.WP.Proof.Local.FixedTuple.Conjugation
import Papers.WP.Proof.Local.CosetUnfolding.SubgroupSurface

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric
open scoped UpperHalfPlane Classical Pointwise ENNReal
namespace WP.V5.Stage1.CosetAdjustment
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.CosetUnfolding

/-- Replacing a genuine original transporter by the LITERAL quotient `.out`
representative preserves the subgroup's primitive tuple and the true core
collar/window. No preferred or equivariant representative is assumed. -/
theorem actual_coset_representative_adjustment (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    (C : Set ℍ) (hInv : ∀k : H,((k : Deck Gamma) : PSL2)•C=C)
    (d : Deck Gamma) {j : ℕ} (a : Fin j→PSL2)
    (hPrim : ∀i,IsPrimitiveIn (subgroupPSL Gamma H) ((d : PSL2)⁻¹*a i*(d : PSL2)))
    (haInj : Function.Injective a) (x : ℍ) (R rho : ℝ)
    (hWindow : ∀i,dist x (a i•x)≤R) (hRoot : infDist ((d : PSL2)⁻¹•x) C≤rho) :
    let q : Deck Gamma⧸H:=QuotientGroup.mk d
    (∀i,IsPrimitiveIn (subgroupPSL Gamma H) ((q.out : PSL2)⁻¹*a i*(q.out : PSL2))) ∧
    Function.Injective (fun i=>(q.out : PSL2)⁻¹*a i*(q.out : PSL2)) ∧
    infDist ((q.out : PSL2)⁻¹•x) C≤rho ∧
    (∀i,dist ((q.out : PSL2)⁻¹•x)
      (((q.out : PSL2)⁻¹*a i*(q.out : PSL2))•((q.out : PSL2)⁻¹•x))≤R) ∧
    ∀i,a i=(q.out : PSL2)*((q.out : PSL2)⁻¹*a i*(q.out : PSL2))*(q.out : PSL2)⁻¹ :=by
  let q : Deck Gamma⧸H:=QuotientGroup.mk d
  obtain ⟨k,hk⟩:=QuotientGroup.mk_out_eq_mul H d
  have hq : (q.out : PSL2)=(d : PSL2)*((k : Deck Gamma) : PSL2):=congrArg (fun g : Deck Gamma=>(g : PSL2)) hk
  let kH : Deck (subgroupSurface Gamma H):=subgroupDeckEquiv Gamma H k
  have hkH : (kH : PSL2)=((k : Deck Gamma) : PSL2):=rfl
  have hConj (i : Fin j) : (q.out : PSL2)⁻¹*a i*(q.out : PSL2)=
      (kH : PSL2)⁻¹*((d : PSL2)⁻¹*a i*(d : PSL2))*(kH : PSL2):=by
    rw [hq,hkH]
    group
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    have hp:=WP.V5.Local.FixedTuple.primitive_conjugate (subgroupSurface Gamma H) kH⁻¹
      ((d : PSL2)⁻¹*a i*(d : PSL2)) (hPrim i)
    rw [hConj]
    simpa only [Subgroup.coe_inv,inv_inv,subgroupSurface,SubgroupState.group] using hp
  · intro i k he
    apply haInj
    apply (MulAut.conj ((q.out : PSL2)⁻¹)).injective
    simpa only [MulAut.conj_apply,inv_inv] using he
  · have hi:=infDist_image (x:=((k : Deck Gamma) : PSL2)⁻¹•((d : PSL2)⁻¹•x))
      (t:=C) (isometry_smul ℍ (((k : Deck Gamma) : PSL2)))
    rw [smul_inv_smul,Set.image_smul,hInv k] at hi
    have hx : (q.out : PSL2)⁻¹•x=((k : Deck Gamma) : PSL2)⁻¹•((d : PSL2)⁻¹•x):=by
      rw [hq,mul_inv_rev,mul_smul]
    rw [hx]
    exact hi.symm.trans_le hRoot
  · intro i
    change dist ((q.out : PSL2)⁻¹•x)
      (((q.out : PSL2)⁻¹*a i*(q.out : PSL2))•((q.out : PSL2)⁻¹•x))≤R
    calc
      _=dist ((q.out : PSL2)⁻¹•x) ((q.out : PSL2)⁻¹•(a i•x)):=by
        simp only [mul_smul,smul_inv_smul]
      _=dist x (a i•x):=(isometry_smul ℍ ((q.out : PSL2)⁻¹)).dist_eq _ _
      _≤R:=hWindow i
  · intro i
    group

/-- Exact original tuple reconstruction under a fixed literal coset
representative. This supplies the injectivity direction of a cover code. -/
theorem reconstructed_tuple_pair_unique (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    {j : ℕ} (q r : Deck Gamma⧸H) (a b c d : Fin j→PSL2)
    (ha : ∀i,(q.out : PSL2)⁻¹*a i*(q.out : PSL2)=(q.out : PSL2)⁻¹*c i*(q.out : PSL2))
    (hb : ∀i,(r.out : PSL2)⁻¹*b i*(r.out : PSL2)=(r.out : PSL2)⁻¹*d i*(r.out : PSL2)) :
    a=c ∧ b=d :=by
  constructor
  · funext i
    apply (MulAut.conj ((q.out : PSL2)⁻¹)).injective
    simpa only [MulAut.conj_apply,inv_inv] using ha i
  · funext i
    apply (MulAut.conj ((r.out : PSL2)⁻¹)).injective
    simpa only [MulAut.conj_apply,inv_inv] using hb i

/-- Exact readout in the original frame. No class-function or simultaneous
conjugation invariance of a test is required. -/
theorem normalized_tuple_readout (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    {j : ℕ} (q : Deck Gamma⧸H) (z : PSL2) (a : Fin j→PSL2) :
    (fun i=>((q.out : PSL2)⁻¹*z)⁻¹*((q.out : PSL2)⁻¹*a i*(q.out : PSL2))*
      ((q.out : PSL2)⁻¹*z))=(fun i=>z⁻¹*a i*z) :=by
  funext i
  group

/-- A completely arbitrary JOINT NN test is preserved at BOTH independent
root frames by the literal coset-representative changes. -/
theorem normalized_joint_test (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    {j : ℕ} (q r : Deck Gamma⧸H) (z w : PSL2) (a b : Fin j→PSL2)
    (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞) :
    F (fun i=>((q.out : PSL2)⁻¹*z)⁻¹*((q.out : PSL2)⁻¹*a i*(q.out : PSL2))*
        ((q.out : PSL2)⁻¹*z))
      (fun i=>((r.out : PSL2)⁻¹*w)⁻¹*((r.out : PSL2)⁻¹*b i*(r.out : PSL2))*
        ((r.out : PSL2)⁻¹*w))=
      F (fun i=>z⁻¹*a i*z) (fun i=>w⁻¹*b i*w) :=by
  rw [normalized_tuple_readout,normalized_tuple_readout]

end WP.V5.Stage1.CosetAdjustment
