import Papers.WP.Proof.Combinatorics.ProfileCover.Finite
import Papers.WP.Proof.Combinatorics.RootedGenus.GenusSum

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators Classical
universe u v
namespace WP.V5.SphereProfile
open WP WP.External WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.ProfileCover WP.V5.Stage1.CarrierCut

/-- An ACTUAL original sphere Euler allocation forces all component
genera to vanish and the full original multigraph Euler equality. -/
theorem actual_sphere_allocation_zero {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)
 (U:Finset (Fin q))(h a:Fin q→ℕ)(ha:a∈completeGenusFamily r U h 0):
 a=(fun _=>0) ∧(∀i∈U,h i=0) ∧r+1=q ∧genusDeficit r q U h=0:=by
 have hh:=(completeGenusFamily_exact S hS U h 0 a).mp ha
 have hc:q≤r+1:=connected_components_le S.emptyCuspData hS
 have hsum:(∑i,a i)=0:=by omega
 have hz:a=(fun _=>0):=by
  funext i
  have hi:=Finset.single_le_sum (f:=a) (fun j _=>Nat.zero_le (a j)) (Finset.mem_univ i)
  omega
 have hRoot:∀i∈U,h i=0:=by
  intro i hi
  have ht:=hh.1 i hi
  rw [hz] at ht
  exact ht.symm
 have hEuler:r+1=q:=by omega
 refine ⟨hz,hRoot,hEuler,?_⟩
 have hDef:=genusDeficit_balance S hS U h
 have hs:(∑i∈U,h i)=0:=Finset.sum_eq_zero (fun i hi=>hRoot i hi)
 omega

/-- The COMPLETE original genus family in genus zero is exactly its
unique zero allocation, or empty when root/Euler data are incompatible. -/
theorem complete_sphere_genus_family {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)
 (U:Finset (Fin q))(h:Fin q→ℕ):
 completeGenusFamily r U h 0=
  if (∀i∈U,h i=0)∧r+1=q then {fun _=>0} else ∅:=by
 ext a
 by_cases hOK:(∀i∈U,h i=0)∧r+1=q
 · rw [ite_eq_left hOK,Finset.mem_singleton]
   constructor
   · intro ha
     exact (actual_sphere_allocation_zero S hS U h a ha).1
   · intro ha
     subst a
     apply (completeGenusFamily_exact S hS U h 0 _).mpr
     refine ⟨fun i hi=>(hOK.1 i hi).symm,?_⟩
     simpa only [Finset.sum_const_zero,zero_add] using hOK.2
 · rw [ite_eq_right hOK]
   constructor
   · intro ha
     have hh:=actual_sphere_allocation_zero S hS U h a ha
     exact False.elim (hOK ⟨hh.2.1,hh.2.2.1⟩)
   · intro ha
     exact False.elim (Finset.notMem_empty a ha)

/-- The literal full sphere genus/cusp kernel has exactly one genus
allocation. Cusp labels, all stability tests and physical volumes remain. -/
theorem actual_sphere_joint_kernel (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))(h d:Fin q→ℕ)
 (n:ℕ)(x:Fin r→ℝ):
 jointKernel P G S U h d 0 n x=
  if (∀i∈U,h i=0)∧r+1=q then rootCuspKernel P G S U d (fun _=>0) n x else 0:=by
 unfold jointKernel
 rw [complete_sphere_genus_family S hS U h]
 split_ifs <;> simp only [Finset.sum_singleton,Finset.sum_empty]

end WP.V5.SphereProfile
