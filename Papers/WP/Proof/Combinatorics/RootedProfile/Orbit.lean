import Papers.WP.Proof.Combinatorics.RootedProfile.Ratio

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.RootedProfile
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedOrbit
variable {r q g n : ℕ}

/-- Filter ORIGINAL orbit classes by their actual chosen-realization root
genera, inherited cusp histograms and literal outside profile. These are
ordinary original finite data, not a desired bound or integration field. -/
def profileOrbits {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    (S : CutSkeleton r q) (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)))
    (U : Finset (Fin q)) (h d : Fin q → ℕ) (A : Finset (Fin (Finset.univ\U).card → ℕ)) :
    Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)) :=
  F.filter (fun o => (∀ i∈U, (CutGraphOrbits.allocation T S o).1 i=h i) ∧
    (∀ i∈U, cutCuspHistogram (CutGraphOrbits.allocation T S o).2 i=d i) ∧
    outsideGenus U (CutGraphOrbits.allocation T S o).1∈A)

def profileAssignments (r : ℕ) (U : Finset (Fin q)) (h : Fin q → ℕ) (g n : ℕ)
    (A : Finset (Fin (Finset.univ\U).card → ℕ)) : Finset ((Fin q → ℕ)×(Fin n → Fin q)) :=
  (profileGenusFamily r U h g A).product Finset.univ

lemma profile_assignments_sum (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (g n : ℕ) (A : Finset (Fin (Finset.univ\U).card → ℕ)) (x : Fin r → ℝ) :
    (∑ t∈profileAssignments r U h g n A, assignmentWeight P G S U d x t)=profileKernel P G S U h d g n A x := by
  unfold profileAssignments
  simpa only [Finset.product_eq_sprod,profileKernel,rootCuspKernel,assignmentWeight] using
    (Finset.sum_product (profileGenusFamily r U h g A) (Finset.univ : Finset (Fin n → Fin q))
      (fun t => assignmentWeight P G S U d x t))

/-- Genuine ORIGINAL orbit sum for a fixed explicit exterior profile injects
into the SAME-G profile kernel. No profile cardinality or per-class MI is an
assumption; the orbit restriction is an explicit original-data filter. -/
theorem actual_profile_orbit_sum_le
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    (S : CutSkeleton r q) (hS : S.Connected)
    (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)))
    (U : Finset (Fin q)) (h d : Fin q → ℕ) (A : Finset (Fin (Finset.univ\U).card → ℕ))
    (hA : ∀ a∈A, (∑ j, a j)=g-genusDeficit r q U h)
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    (∑ o∈profileOrbits T S F U h d A, (T.cut o.val).volumeProduct G x)≤profileKernel P G S U h d g n A x := by
  let f := CutGraphOrbits.allocation T S (g:=g) (n:=n)
  have hinj : Function.Injective f := CutGraphOrbits.allocation_injective T S
  have hsub : (profileOrbits T S F U h d A).image f ⊆ profileAssignments r U h g n A := by
    intro t ht
    obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hr,_hc,ha⟩ := (Finset.mem_filter.mp ho).2
    apply Finset.mem_product.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    exact (profileGenusFamily_exact S hS U h g A hA (f o).1).mpr
      ⟨hr,CutGraphOrbits.allocation_euler T S o,ha⟩
  calc
    _ = ∑ t∈(profileOrbits T S F U h d A).image f, assignmentWeight P G S U d x t := by
      rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
      apply Finset.sum_congr rfl
      intro o ho
      have hc := (Finset.mem_filter.mp ho).2.2.1
      exact (original_assignmentWeight P G H T S o U d hc x hx).symm
    _ ≤ ∑ t∈profileAssignments r U h g n A, assignmentWeight P G S U d x t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => assignmentWeight_nonneg P G S U d x t)
    _ = _ := profile_assignments_sum P G S U h d g n A x

end WP.V5.Stage1.RootedProfile
