import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStarGenus

/-! The left genus and the left boundary slots are read from the ordered graph. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.External
variable {g n r : ℕ} {i : Fin n} {D E : MulticurveCutData n r}

namespace Star

variable {S : Fixed} {i : Fin S.n} {L : List ℝ}
variable {D E : MulticurveCutData S.n 2}
variable (B : BoundaryList S i L) (P : Star S.g i D) (Q : Star S.g i E)

def leftSlots : Finset ℕ :=
  (Finset.univ.filter fun a : Other L => D.cuspVertex (B.get a).val = P.far 0).image Subtype.val

theorem left_mem (a : Other L) :
    a.val ∈ P.leftSlots B ↔ D.cuspVertex (B.get a).val = P.far 0 := by
  simp only [leftSlots,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨b,hb,h⟩
    rwa [← Subtype.ext h]
  exact fun h => ⟨a,h,rfl⟩

theorem left_bound : P.leftSlots B ⊆ Finset.range L.length := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
  exact b.property

def profile : Kind S.g L :=
  if h : P.far 0 = P.far 1 then none else
    some (⟨D.genus (P.far 0),Finset.mem_range.mpr (by have := P.two_outer h; omega)⟩,
          ⟨P.leftSlots B,Finset.mem_powerset.mpr (P.left_bound B)⟩)

theorem profile_eq :
    P.profile B = Q.profile B ↔
      ((P.far 0 = P.far 1 ↔ Q.far 0 = Q.far 1) ∧
      (P.far 0 ≠ P.far 1 → D.genus (P.far 0) = E.genus (Q.far 0) ∧
        P.leftSlots B = Q.leftSlots B)) := by
  by_cases h : P.far 0 = P.far 1 <;> by_cases t : Q.far 0 = Q.far 1 <;>
    simp [profile,h,t,Subtype.ext_iff]

theorem iso_profile (φ : D.Isomorphism E) : P.profile B = Q.profile B := by
  rw [profile_eq]
  constructor
  · rw [← P.iso_far Q φ,← P.iso_far Q φ,Equiv.apply_eq_iff_eq]
  intro _
  refine ⟨by rw [← P.iso_far Q φ,φ.genus_eq],?_⟩
  ext a
  by_cases h : a ∈ Finset.range L.length
  · let b : Other L := ⟨a,h⟩
    change b.val ∈ _ ↔ b.val ∈ _
    rw [left_mem,left_mem,← P.iso_far Q φ,← φ.cusp_eq,Equiv.apply_eq_iff_eq]
  exact iff_of_false (fun t => h (P.left_bound B t)) (fun t => h (Q.left_bound B t))

end Star
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
