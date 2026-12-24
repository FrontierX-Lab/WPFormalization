import Papers.WP.Proof.Local.DisjointCarriers.PrescribedCuffStabilizers
import Papers.WP.Proof.Geometry.ActualCoreBoundary.Halfplane

/-! Precisely invariant exterior halfplanes for all labelled positive cuffs
of the same prescribed child's actual deck group. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.BasedCarrier WP.V5.Local.Representation
open WP.V5.Local.CoreCover WP.V5.Spectral.QuotientConjugacyProof
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicBoundary WP.V5.Stage1.CoreBoundary

private theorem outside_open (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) :
    IsOpen (wallOutside C o ho i) :=
  isOpen_lt (by fun_prop) continuous_const

private theorem outside_closure (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) :
    closure (wallOutside C o ho i) = wallOutside C o ho i ∪ i.val := by
  let P := wallFrame C o ho i
  have hp : range (conjugateAxis P) = i.val := (wallFrame_spec C o ho i).1
  have hCl : closure (wallOutside C o ho i) ⊆ {x : ℍ | (P⁻¹ • x).re ≤ 0} := by
    apply closure_minimal _ (isClosed_le (by fun_prop) continuous_const)
    intro x hx
    exact (show (P⁻¹ • x).re < 0 from hx).le
  apply le_antisymm
  · intro z hz
    rcases lt_or_eq_of_le (show (P⁻¹ • z).re ≤ 0 from hCl hz) with hs | hs
    · exact Or.inl hs
    · exact Or.inr (hp ▸ (frame_axis_iff P z).mpr hs)
  · rw [← hp,union_subset_iff]
    exact ⟨subset_closure,axis_subset_closure_negative P⟩

private theorem outside_frontier (C : Set ℍ) (hC : IsClosed C) (hconv : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) :
    frontier (wallOutside C o ho i) = i.val := by
  rw [frontier,(outside_open C o ho i).interior_eq,outside_closure]
  ext z
  constructor
  · rintro ⟨hz | hz,hn⟩
    · exact (hn hz).elim
    · exact hz
  · intro hz
    refine ⟨Or.inr hz,fun he => ?_⟩
    exact (Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho i))
      he (hC.frontier_subset (i.property.choose_spec.2 hz))

private theorem support_walls_disjoint (C : Set ℍ) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (i j : BoundaryWall C) (hij : i ≠ j) :
    Disjoint i.val j.val := by
  apply Set.disjoint_left.mpr
  intro x hix hjx
  let P := wallFrame C o ho i
  let Q := wallFrame C o ho j
  have hP : range (conjugateAxis P) = i.val := (wallFrame_spec C o ho i).1
  have hQ : range (conjugateAxis Q) = j.val := (wallFrame_spec C o ho j).1
  have hSideP (t : ℝ) : 0 ≤ (Q⁻¹ • conjugateAxis P t).re :=
    wall_inside_nonneg C hconv o ho j _ (hc.frontier_subset
      (i.property.choose_spec.2 (hP ▸ mem_range_self t)))
  have hSideQ (t : ℝ) : 0 ≤ (P⁻¹ • conjugateAxis Q t).re :=
    wall_inside_nonneg C hconv o ho i _ (hc.frontier_subset
      (j.property.choose_spec.2 (hQ ▸ mem_range_self t)))
  obtain ⟨s,hs⟩ := hP.symm ▸ hix
  obtain ⟨t,ht⟩ := hQ.symm ▸ hjx
  apply hij
  apply Subtype.ext
  rw [← hP,← hQ]
  exact le_antisymm
    (conjugateAxis_subset_of_one_sided P Q hSideP s (hs.symm ▸ (hQ.symm ▸ hjx)))
    (conjugateAxis_subset_of_one_sided Q P hSideQ t (ht.symm ▸ (hP.symm ▸ hix)))

private theorem disjoint_closed_exteriors (C : Set ℍ) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (o : ℍ) (ho : o ∈ interior C)
    (i j : BoundaryWall C) (hij : i ≠ j) :
    Disjoint (closure (wallOutside C o ho i)) (closure (wallOutside C o ho j)) := by
  have hWalls := support_walls_disjoint C hc hconv o ho i j hij
  have hi := Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho i)
  have hj := Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho j)
  rw [outside_closure,outside_closure]
  apply Set.disjoint_left.mpr
  intro z h₁ h₂
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · have hn := wallOutside_other_positive_of_disjoint C hc hconv o ho i j hWalls z h₂
    exact hn.not_gt h₁
  · exact hi h₁ (hc.frontier_subset (j.property.choose_spec.2 h₂))
  · exact hj h₂ (hc.frontier_subset (i.property.choose_spec.2 h₁))
  · exact Set.disjoint_left.mp hWalls h₁ h₂

private theorem translate_core_exterior (Γ : SurfaceGroup) (g : Deck Γ)
    (o : ℍ) (ho : o ∈ interior (coreDomain Γ.val.group)) (i : BoundaryWall (coreDomain Γ.val.group)) :
    ∃ j : BoundaryWall (coreDomain Γ.val.group),
      (fun z : ℍ => (g : PSL2) • z) '' i.val = j.val ∧
      (fun z : ℍ => (g : PSL2) • z) '' wallOutside (coreDomain Γ.val.group) o ho i =
        wallOutside (coreDomain Γ.val.group) o ho j := by
  let C := coreDomain Γ.val.group
  let E : ℍ ≃ₜ ℍ := Homeomorph.smul (g : PSL2)
  let P := wallFrame C o ho i
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (g : PSL2)
  have hAct (z : ℍ) : (g : PSL2) • z = A • z := by rw [← hA]; rfl
  let Q := A * P
  have hG : Γ.val.group.map (MulAut.conj (g : PSL2)).toMonoidHom = Γ.val.group :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (Γ.val.group.le_normalizer g.property)
  have hC : E '' C = C := (conjugate_coreDomain Γ Γ (g : PSL2) hG).symm
  have hO : (g : PSL2) • o ∈ interior C := by
    change E o ∈ interior C
    rw [← hC, ← E.image_interior]
    exact mem_image_of_mem E ho
  have hLine : range (conjugateAxis Q) = E '' i.val := by
    rw [← (wallFrame_spec C o ho i).1,← range_comp]
    congr 1
    funext t
    change (A*P) • axis t = (g : PSL2) • (P • axis t)
    rw [hAct,mul_smul]
  have hFront : E '' i.val ⊆ frontier C := by
    rw [← hC, ← E.image_frontier]
    exact image_mono i.property.choose_spec.2
  let j : BoundaryWall C := ⟨E '' i.val,Q,hLine,hFront⟩
  have hQ (z : ℍ) : Q⁻¹ • ((g : PSL2) • z) = P⁻¹ • z := by
    rw [hAct]
    simp only [Q,mul_inv_rev,mul_smul,inv_smul_smul]
  have hPos : 0 < (Q⁻¹ • ((g : PSL2) • o)).re := by
    rw [hQ]
    exact (wallFrame_spec C o ho i).2
  have hIJ (x : ℍ) : x ∈ wallOutside C o ho i ↔ (g : PSL2) • x ∈ wallOutside C o ho j := by
    change (P⁻¹ • x).re < 0 ↔ ((wallFrame C o ho j)⁻¹ • ((g : PSL2) • x)).re < 0
    rw [← hQ x]
    exact same_axis_positive_negative_iff Q (wallFrame C o ho j)
      (hLine.trans (wallFrame_spec C o ho j).1.symm) ((g : PSL2) • o) hPos
      (wall_interior_positive C (coreDomain_convex Γ.val.group) o ho j _ hO) _
  refine ⟨j,rfl,?_⟩
  ext z
  obtain ⟨x,rfl⟩ := E.surjective z
  change E x ∈ E '' wallOutside C o ho i ↔ E x ∈ wallOutside C o ho j
  rw [E.injective.mem_set_image]
  exact hIJ x

variable {Q : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem Q.val n}
  {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)

local notation "Γ" => BorderedWP.markedImage ρ
local notation "C" => coreDomain (BorderedWP.markedImage ρ).val.group
local notation "I" => {i : Fin n // 0 < L i}

/-- The actual closed exterior halfplanes, taken inside the hyperbolic
plane, are precisely invariant under each positive labelled cuff subgroup
and have disjoint translates for every other pair of indices or cosets.
Any actual inward axis frame selects this same exterior halfplane. -/
theorem actual_labelled_boundary_halfplanes_precisely_invariant :
    ∃ E : I → Set ℍ,
      (∀ i, IsOpen (E i) ∧ (E i).Nonempty ∧
        frontier (E i) = axisSet (ρ.val.hom (P.generator i.val)) ∧ Disjoint (E i) C) ∧
      (∀ (i : I) (F : SL(2, ℝ)), range (conjugateAxis F) =
        axisSet (ρ.val.hom (P.generator i.val)) →
        (∀ z ∈ C, 0 ≤ (F⁻¹ • z).re) → E i = {z : ℍ | (F⁻¹ • z).re < 0}) ∧
      ∀ (i j : I) (g : Deck Γ),
        let same := i = j ∧ g ∈ Subgroup.zpowers (labelledBoundaryDeck ρ i.val)
        (same → (fun z : ℍ => (g : PSL2) • z) '' closure (E i) = closure (E j)) ∧
        (¬same → Disjoint ((fun z : ℍ => (g : PSL2) • z) '' closure (E i)) (closure (E j))) := by
  obtain ⟨o,ho⟩ := ρ.property.core_interior_nonempty
  have hConv := coreDomain_convex (Γ).val.group
  have hClose := coreDomain_closed (Γ).val.group
  let W (i : I) : BoundaryWall C := ⟨axisSet (ρ.val.hom (P.generator i.val)), by
    obtain ⟨a,ha,b,hb,htr⟩ := ρ.property.boundary_axial i.val i.property
    obtain ⟨F,hF,_⟩ := actual_axis_frame _ a ha b hb htr
    refine ⟨F,?_,ρ.property.boundary_frontier i.val i.property⟩
    rw [axisSet_eq_range _ a ha b hb htr, show a = conjugateAxis F from funext hF]⟩
  let E (i : I) := wallOutside C o ho (W i)
  refine ⟨E,fun i => ?_,fun i F hF hIn => ?_,fun i j g => ?_⟩
  · have hN : (closure (E i)).Nonempty := by
      change (closure (wallOutside C o ho (W i))).Nonempty
      rw [outside_closure]
      obtain ⟨F,hF,_⟩ := (W i).property
      exact ⟨conjugateAxis F 0,Or.inr (hF ▸ mem_range_self 0)⟩
    exact ⟨outside_open C o ho (W i),hN.of_closure,
      outside_frontier C hClose hConv o ho (W i),wallOutside_disjoint_domain C hConv o ho (W i)⟩
  · have hPos : 0 < (F⁻¹ • o).re := by
      rcases lt_or_eq_of_le (hIn o (interior_subset ho)) with hp | hz
      · exact hp
      · have hAxis : o ∈ axisSet (ρ.val.hom (P.generator i.val)) :=
          hF ▸ (frame_axis_iff F o).mpr hz.symm
        have hm : o ∈ frontier C := (W i).property.choose_spec.2 hAxis
        exact (hm.2 ho).elim
    ext z
    exact same_axis_positive_negative_iff (wallFrame C o ho (W i)) F
      ((wallFrame_spec C o ho (W i)).1.trans hF.symm) o
      (wallFrame_spec C o ho (W i)).2 hPos z
  · dsimp only
    obtain ⟨V,hV,hE⟩ := translate_core_exterior Γ g o ho (W i)
    have hClosed : (fun z : ℍ => (g : PSL2) • z) '' closure (E i) =
        closure (wallOutside C o ho V) := by
      exact ((Homeomorph.smul (g : PSL2)).image_closure _).trans (congrArg closure hE)
    have hLabel : V = W j ↔ i = j ∧ g ∈ Subgroup.zpowers (labelledBoundaryDeck ρ i.val) := by
      have hAxis := actual_labelled_boundary_translate_eq_iff ρ i.val j.val i.property j.property g
      constructor
      · intro h
        rw [h] at hV
        obtain ⟨he,hgroup⟩ := hAxis.mp hV
        exact ⟨Subtype.ext he,hgroup⟩
      · rintro ⟨he,hgroup⟩
        apply Subtype.ext
        exact hV.symm.trans (hAxis.mpr ⟨congrArg Subtype.val he,hgroup⟩)
    rw [hClosed]
    exact ⟨fun h => congrArg (fun U => closure (wallOutside C o ho U)) (hLabel.mpr h),
      fun h => disjoint_closed_exteriors C hClose hConv o ho V (W j) (h ∘ hLabel.mp)⟩

end WP.V5.Stage1.DisjointCarriers
