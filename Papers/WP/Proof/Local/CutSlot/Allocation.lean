import Papers.WP.Proof.Local.CutSlot.BoundaryCounts
import Papers.WP.Proof.Statements.Basic

noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace WP.V5.Local.CutSlot
open WP.External
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)

def blockVertex (b : {s // s ∈ blocks D c lab}) : Fin D.components :=
  ((outsideBlockEquiv D c lab).symm b).val

def blockGenus (b : {s // s ∈ blocks D c lab}) : ℕ := D.genus (blockVertex D c lab b)

def blockCusps (b : {s // s ∈ blocks D c lab}) : ℕ := cuspCount D (blockVertex D c lab b)

lemma blockVertex_ne (b : {s // s ∈ blocks D c lab}) : blockVertex D c lab b ≠ c :=
  ((mem_outsideVertices D c lab _).mp ((outsideBlockEquiv D c lab).symm b).property).1

lemma blockFiber_eq (b : {s // s ∈ blocks D c lab}) :
    outerFiber D c lab (blockVertex D c lab b)=b.val :=
  congrArg Subtype.val ((outsideBlockEquiv D c lab).apply_symm_apply b)

lemma allocation_cusps
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c)
    (hConnected : D.ConnectedWithin Finset.univ) :
    (∑ b : {s // s ∈ blocks D c lab}, blockCusps D c lab b)+cuspCount D c=n := by
  change (∑ b, cuspCount D (((outsideBlockEquiv D c lab).symm b).val))+cuspCount D c=n
  rw [sum_blocks_eq D c lab (cuspCount D)]
  rw [sum_outside_add D c lab hStar hConnected,sum_cuspCount]

lemma allocation_stable
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c)
    (hStable : ∀ v : Fin D.components, Stable (D.genus v) (D.boundaryCount v))
    (b : {s // s ∈ blocks D c lab}) :
    1 ≤ 2*(blockGenus D c lab b : ℤ)+blockCusps D c lab b+b.val.card-2 := by
  have hs := hStable (blockVertex D c lab b)
  rw [outside_boundaryCount D c lab hStar _ (blockVertex_ne D c lab b),blockFiber_eq] at hs
  change 2 < 2*D.genus (blockVertex D c lab b)+(cuspCount D (blockVertex D c lab b)+b.val.card) at hs
  have hsZ : 2 < 2*(D.genus (blockVertex D c lab b) : ℤ)+
      ((cuspCount D (blockVertex D c lab b) : ℤ)+b.val.card) := by exact_mod_cast hs
  change 1 ≤ 2*(D.genus (blockVertex D c lab b) : ℤ)+cuspCount D (blockVertex D c lab b)+b.val.card-2
  omega

/-- Full one-carrier genus/cusp/stability allocation, derived from the actual
cut Euler identity and ordinary component stability. In particular, the
source allocation equation itself is NOT an interface field. -/
theorem admissibleAllocation
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c)
    (hConnected : D.ConnectedWithin Finset.univ)
    (hStable : ∀ v : Fin D.components, Stable (D.genus v) (D.boundaryCount v))
    (hExterior : ∃ i : Fin k, oppositeVertex D c lab i ≠ c) (g : ℕ)
    (hEuler : (∑ v : Fin D.components, D.genus v)+r+1=g+D.components) :
    (toSlotPattern D c lab hExterior).AdmissibleAllocation g n (D.genus c) (cuspCount D c)
      (blockGenus D c lab) (blockCusps D c lab) := by
  refine ⟨allocation_cusps D c lab hStar hConnected,?_,allocation_stable D c lab hStar hStable⟩
  exact outside_genus D c lab hStar hConnected hExterior g hEuler

/-- The large-genus conclusion produces the exterior witness, rather than
silently demanding an exterior component for every prelimit surface. -/
theorem large_genus_admissibleAllocation
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c)
    (hConnected : D.ConnectedWithin Finset.univ)
    (hStable : ∀ v : Fin D.components, Stable (D.genus v) (D.boundaryCount v))
    (g : ℕ) (hEuler : (∑ v : Fin D.components, D.genus v)+r+1=g+D.components)
    (hLarge : D.genus c+k < g) :
    ∃ hExterior : ∃ i : Fin k, oppositeVertex D c lab i ≠ c,
      (toSlotPattern D c lab hExterior).AdmissibleAllocation g n (D.genus c) (cuspCount D c)
        (blockGenus D c lab) (blockCusps D c lab) := by
  exact ⟨exterior_of_large_genus D c lab hStar hConnected g hEuler hLarge,
    admissibleAllocation D c lab hStar hConnected hStable _ g hEuler⟩

end WP.V5.Local.CutSlot
