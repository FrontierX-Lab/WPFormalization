import Papers.WP.Proof.Combinatorics.RootedLeading.Root
import Papers.WP.Proof.Combinatorics.AnchoredMI.Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.RootedLeading
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedClasses
open WP.V5.Stage1.RootedNonleading WP.V5.Stage1.ProfileNonleading
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r q : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ)

/-- Original selected-root class subset with the literal original source
leading genus/incidence pattern. Source-range independence is proved below. -/
def leadingClassSet : Finset (RootedOrbits T S U h (g:=g) (n:=n)) :=
  (rootedClassSet T S U h d).filter (fun o => OriginalLeading S U h (selectedGenus T S U h o))

/-- Literal original leading Euler/genus kernel, retaining every original
cusp assignment in rootCuspKernel and the exact admissible genus family. -/
def leadingKernel (x : Fin r → ℝ) : ℝ :=
  ∑ a∈(completeGenusFamily r U h g).filter (OriginalLeading S U h), rootCuspKernel P G S U d a n x

/-- On each TRUE selected leading class, original Euler and literal source
leading conditions produce one named genus-g exterior root and no other
positive genus. No planar-orbit or root-existence field is supplied. -/
theorem actual_leading_allocation_root (hS : S.Connected) (hU : U.Nonempty)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (o : RootedOrbits T S U h (g:=g) (n:=n)) (ho : o∈leadingClassSet T S U h d) :
    ∃ root : Fin q, root∈WP.V5.Stage1.ProfileCover.stableOutside S U (selectedGenus T S U h o) ∧
      selectedGenus T S U h o root=g ∧ ∀ i, i≠root → selectedGenus T S U h o i=0 :=
  original_leading_genus_root S hS U hU h (selectedGenus T S U h o)
    (selectedRealization_roots T S U h o) (realization_euler T S o.val (selectedRealization T S U h o))
    hCover (Finset.mem_filter.mp ho).2

/-- Correct full-orbifold coefficient is EXACTLY one on every original
leading class. This uses only the derived parent-genus root/tree orientation
index; no one-handle-zero hypothesis or dependency enters. -/
theorem actual_leading_class_coefficient_one (hS : S.Connected) (hU : U.Nonempty)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (hg : 2 ≤ g) (o : RootedOrbits T S U h (g:=g) (n:=n))
    (ho : o∈leadingClassSet T S U h d) : T.coefficient o.val=1 := by
  obtain ⟨root,_,hr,hz⟩ := actual_leading_allocation_root T S U h d hS hU hCover o ho
  let a := selectedGenus T S U h o
  let O : WP.V5.Stage1.AnchoredLeading.AnchoredOrbits T S a (g:=g) (n:=n) :=
    ⟨o.val,⟨selectedRealization T S U h o,rfl⟩⟩
  exact WP.V5.Stage1.AnchoredMI.actual_anchored_coefficient_one T S a root hg hr hz O

/-- Exact TRUE original leading class sum=literal leading genus/cusp kernel,
from the genuine complete assignment equivalence, not a class count premise. -/
theorem actual_leading_class_sum_eq_kernel (hS : S.Connected) (hU : U.Nonempty)
    (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g)
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    (∑ o∈leadingClassSet T S U h d (g:=g) (n:=n), (T.cut o.val).volumeProduct G x)=
      leadingKernel (G:=G) S U h d x (g:=g) (n:=n) := by
  have he := weighted_rooted_class_sum T S hS U hU h hlarge (n:=n) d
    (fun a => if OriginalLeading S U h a then 1 else 0) x hx
  simpa only [leadingClassSet,leadingKernel,Finset.sum_filter,ite_mul,zero_mul,one_mul] using he

/-- Exact finite partition of every original rooted class functional into
its source leading and nonleading parts. This alone assumes no geometry,
class asymptotic, measure or selected-realization independence. -/
theorem class_sum_partition {M : Type*} [AddCommMonoid M]
    (f : RootedOrbits T S U h (g:=g) (n:=n) → M) :
    (∑ o∈rootedClassSet T S U h d, f o)=
      (∑ o∈leadingClassSet T S U h d, f o)+(∑ o∈nonleadingClassSet T S U h d, f o) := by
  exact (Finset.sum_filter_add_sum_filter_not (rootedClassSet T S U h d)
    (fun o => OriginalLeading S U h (selectedGenus T S U h o)) f).symm

/-- The leading filter has its intrinsic existence-of-ACTUAL-realization
meaning in the unchanged source range, including all inherited cusp labels. -/
theorem leadingClassSet_mem_iff_realization (hS : S.Connected) (hU : U.Nonempty)
    (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g)
    (o : RootedOrbits T S U h (g:=g) (n:=n)) :
    o∈leadingClassSet T S U h d ↔
      ∃ R : S.Realization (T.cut o.val),
        (∀ i∈U, R.genus i=h i) ∧ (∀ i∈U, cutCuspHistogram R.cusps i=d i) ∧ OriginalLeading S U h R.genus := by
  constructor
  · intro ho
    obtain ⟨hr,hL⟩ := Finset.mem_filter.mp ho
    exact ⟨selectedRealization T S U h o,selectedRealization_roots T S U h o,
      (Finset.mem_filter.mp hr).2,hL⟩
  · rintro ⟨R,hr,hc,hL⟩
    have he := selected_assignments_eq_of_realization T S hS U hU h hlarge o R hr
    apply Finset.mem_filter.mpr
    refine ⟨(rootedClassSet_mem_iff_realization T S U h hS hU hlarge d o).mpr ⟨R,hr,hc⟩,?_⟩
    rw [he.1]
    exact hL

end WP.V5.Stage1.RootedLeading
