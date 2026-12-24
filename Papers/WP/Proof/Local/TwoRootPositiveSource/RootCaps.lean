import Papers.WP.Proof.Local.TwoRootPositiveSource.Product
import Papers.WP.Proof.Local.TwoRootPooledCodes.Roots

/-! The actual eligible root cap survives the complete allocation change.
It is never discarded before the fixed-root-type asymptotic is applied. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal
namespace WP.V5.Stage1.PositivePairSource
open WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.Stage1.RootedMatchingIndex WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair
open WP.V5.Stage1.CutBoundary
open WP.V5.BoundaryRelabelProposal.Actual

/-- The original actual genus/boundary cap is transported by the SAME
whole descriptor matching, for each root separately. -/
theorem rooted_matching_type_cap {n r : ℕ} (D E : MulticurveCutData n r)
    (rootsD : Fin 2→Fin D.components) (rootsE : Fin 2→Fin E.components)
    (I : RootedMatching D E rootsD rootsE) (M : ℕ)
    (hcap : ∀i,2*D.genus (rootsD i)+D.boundaryCount (rootsD i)≤M+2) :
    ∀i,2*E.genus (rootsE i)+E.boundaryCount (rootsE i)≤M+2:=by
  intro i
  have hg:=I.val.genus_eq (rootsD i)
  have hb:=I.val.boundaryCount_eq (rootsD i)
  rw [I.property i] at hg hb
  rw [hg,←hb]
  exact hcap i

variable {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
  (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)))
  (h : Fin (Fintype.card (Vertex p)+1)→ℕ)
  (sigma : Fin n→Fin (Fintype.card (Vertex p)+1))

/-- Complete first root-slot fibre on the independent two-root skeleton.
Its incidence is independent of genus and every original cusp assignment. -/
def independentFirstLab : Fin k1≃CarrierSide ((twoRootSkeleton p e).cutData h sigma)
    (selectedRoots p 0):=
  firstRootLab p (fun _=>0) (fun i : Fin 0=>Fin.elim0 i) e 0 0 (fun i=>Fin.elim0 i)

/-- Complete second root-slot fibre; the two factorials remain separate. -/
def independentSecondLab : Fin k2≃CarrierSide ((twoRootSkeleton p e).cutData h sigma)
    (selectedRoots p 1):=
  secondRootLab p (fun _=>0) (fun i : Fin 0=>Fin.elim0 i) e 0 0 (fun i=>Fin.elim0 i)

theorem independent_first_boundary_count :
    ((twoRootSkeleton p e).cutData h sigma).boundaryCount (selectedRoots p 0)=
      cuspCount ((twoRootSkeleton p e).cutData h sigma) (selectedRoots p 0)+k1:=by
  symm
  simpa only [Fintype.card_fin] using Fintype.card_congr
    (cuspFirstOrdering ((twoRootSkeleton p e).cutData h sigma) (selectedRoots p 0)
      (independentFirstLab p e h sigma))

theorem independent_second_boundary_count :
    ((twoRootSkeleton p e).cutData h sigma).boundaryCount (selectedRoots p 1)=
      cuspCount ((twoRootSkeleton p e).cutData h sigma) (selectedRoots p 1)+k2:=by
  symm
  simpa only [Fintype.card_fin] using Fintype.card_congr
    (cuspFirstOrdering ((twoRootSkeleton p e).cutData h sigma) (selectedRoots p 1)
      (independentSecondLab p e h sigma))

/-- Actual eligible roots remain in the SAME finite genus/cusp/slot box
after full code transport; this supplies the cutoff for the fixed-type
leading limits without enlarging their quantifiers. -/
theorem actual_eligible_code_root_caps (D : MulticurveCutData n r)
    (rho : Fin 2→Fin D.components) (M : ℕ) (he : WP.V5.Stage1.PairCutCover.Eligible D M rho)
    (N : NormalMatching D (rho 0) (rho 1) p) :
    let a:=completeAllocationMatchingEquiv D (rho 0) (rho 1) p N
    (2*a.1.1 (selectedRoots p 0)+
      cuspCount ((twoRootSkeleton p a.2.1).cutData a.1.1 a.1.2) (selectedRoots p 0)+k1≤M+2) ∧
    (2*a.1.1 (selectedRoots p 1)+
      cuspCount ((twoRootSkeleton p a.2.1).cutData a.1.1 a.1.2) (selectedRoots p 1)+k2≤M+2):=by
  let a:=completeAllocationMatchingEquiv D (rho 0) (rho 1) p N
  have hcap : ∀i,2*D.genus ((fun i : Fin 2=>if i=0 then rho 0 else rho 1) i)+
      D.boundaryCount ((fun i : Fin 2=>if i=0 then rho 0 else rho 1) i)≤M+2:=by
    intro i
    fin_cases i
    · exact he.2.1 0
    · exact he.2.1 1
  have hc:=rooted_matching_type_cap D ((twoRootSkeleton p a.2.1).cutData a.1.1 a.1.2)
    (fun i : Fin 2=>if i=0 then rho 0 else rho 1) (selectedRoots p) a.2.2 M hcap
  constructor
  · have ht:=hc 0
    rw [independent_first_boundary_count] at ht
    simpa only [a,CutSkeleton.cutData,Nat.add_assoc] using ht
  · have ht:=hc 1
    rw [independent_second_boundary_count] at ht
    simpa only [a,CutSkeleton.cutData,Nat.add_assoc] using ht

end WP.V5.Stage1.PositivePairSource
