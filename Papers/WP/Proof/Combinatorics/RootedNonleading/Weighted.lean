import Papers.WP.Proof.Combinatorics.RootedClasses.Source
import Papers.WP.Proof.Combinatorics.ProfileNonleading.Matching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.RootedNonleading
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedClasses
open WP.V5.Stage1.ProfileNonleading
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
  (U : Finset (Fin q)) (hU : U.Nonempty) (h : Fin q → ℕ)
  (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g)

include hS hU hlarge in
/-- The genuine complete assignment equivalence transports ANY finite
functional of original genus/cusp assignments, with no integration premise. -/
theorem assignment_sum_reindex {M : Type*} [AddCommMonoid M]
    (f : ((Fin q → ℕ)×(Fin n → Fin q)) → M) :
    (∑ o : RootedOrbits T S U h (g:=g) (n:=n), f (selectedGenus T S U h o,selectedCusps T S U h o))=
      ∑ a∈completeAssignments S U h (g:=g) (n:=n), f a := by
  let e := completeAssignmentEquiv T S hS U hU h hlarge (n:=n)
  calc
    _ = ∑ o : RootedOrbits T S U h (g:=g) (n:=n), f (e o).val := rfl
    _ = ∑ a : completeAssignments S U h (g:=g) (n:=n), f a.val := Equiv.sum_comp e (fun a => f a.val)
    _ = _ := Finset.sum_coe_sort _ f

include hS hU hlarge in
/-- Weighted actual original class=complete genus/cusp kernel identity.
The weight is an arbitrary finite functional of the original genus vector;
no estimate, law, desired asymptotic or positivity is postulated. -/
theorem weighted_rooted_class_sum (d : Fin q → ℕ) (weight : (Fin q → ℕ) → ℝ)
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    (∑ o∈rootedClassSet T S U h d (g:=g) (n:=n),
      weight (selectedGenus T S U h o)*(T.cut o.val).volumeProduct G x)=
    ∑ a∈completeGenusFamily r U h g, weight a*rootCuspKernel P G S U d a n x := by
  let fraw : ((Fin q → ℕ)×(Fin n → Fin q)) → ℝ := fun a =>
    if (∀ i∈U, cutCuspHistogram a.2 i=d i) then weight a.1*(S.cutData a.1 a.2).volumeProduct G x else 0
  rw [rootedClassSet,Finset.sum_filter]
  calc
    _ = ∑ o : RootedOrbits T S U h (g:=g) (n:=n),
        fraw (selectedGenus T S U h o,selectedCusps T S U h o) := by
      apply Finset.sum_congr rfl
      intro o _
      dsimp only [fraw]
      split_ifs
      · rw [selected_volume_eq T S U h o x hx]
      · rfl
    _ = ∑ a∈completeAssignments S U h (g:=g) (n:=n), fraw a :=
      assignment_sum_reindex T S hS U hU h hlarge fraw
    _ = _ := by
      rw [completeAssignments,Finset.sum_filter,Finset.product_eq_sprod,Finset.sum_product]
      apply Finset.sum_congr rfl
      intro a _
      rw [rootCuspKernel,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro sigma _
      by_cases hs : ∀ i, Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i)
      · by_cases hr : ∀ i∈U, cutCuspHistogram sigma i=d i <;> simp [fraw,hs,hr]
      · simp [hs]

/-- Literal original nonleading Euler allocations, using the proved
intrinsic source leading pattern rather than a chosen profile enumeration. -/
def nonleadingGenusFamily : Finset (Fin q → ℕ) :=
  (completeGenusFamily r U h g).filter (fun a => ¬OriginalLeading S U h a)

def nonleadingKernel (d : Fin q → ℕ) (x : Fin r → ℝ) : ℝ :=
  ∑ a∈nonleadingGenusFamily S U h (g:=g), rootCuspKernel P G S U d a n x

def nonleadingClassSet (d : Fin q → ℕ) : Finset (RootedOrbits T S U h (g:=g) (n:=n)) :=
  (rootedClassSet T S U h d).filter (fun o => ¬OriginalLeading S U h (selectedGenus T S U h o))

include hS hU hlarge in
/-- Exact SAME-G nonleading class dictionary across ALL outside genera and
original cusp labels, derived by a finite indicator weight. -/
theorem actual_nonleading_class_sum_eq_kernel (d : Fin q → ℕ)
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    (∑ o∈nonleadingClassSet T S U h d (g:=g) (n:=n), (T.cut o.val).volumeProduct G x)=
      nonleadingKernel (G:=G) S U h d x (g:=g) (n:=n) := by
  have he := weighted_rooted_class_sum T S hS U hU h hlarge (n:=n) d
    (fun a => if OriginalLeading S U h a then 0 else 1) x hx
  simpa only [nonleadingClassSet,nonleadingKernel,nonleadingGenusFamily,Finset.sum_filter,
    ite_not,ite_mul,zero_mul,one_mul] using he

end WP.V5.Stage1.RootedNonleading
