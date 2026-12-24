import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningTrimmedLengths

/-! The trimmed mass at each waist is intrinsic to the complete original
primitive family. The outer waist contributes one half, and every
strictly nested waist contributes two halves. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped UpperHalfPlane MatrixGroups
open Set Finset

namespace WP.V5.Stage1.PruningTrimmedLengths

open WP.Critical WP.External WP.RandomGeometry WP.V5.Stage1.RootLeafIsolation
open WP.RandomGeometry.PlanarCut

section CutTree

variable {n k : ℕ} (D : MulticurveCutData n k) (U : Fin k → Finset (Fin D.components))

/-- Cusp labels detect the strictly interior waists in a planar side of the
original genus-rooted cut tree. -/
theorem internal_edge_iff_strict_nested_cusps
    (hside : ∀ e, D.IsSide e (U e)) (hgen : ∀ e, D.SideGenus (U e) 0)
    (hstable : ∀ v, Stable (D.genus v) (D.boundaryCount v))
    (root : Fin D.components) (hroot : ∀ e, root ∉ U e) (inner outer : Fin k) :
    inner ∈ D.internalEdges (U outer) ↔ D.cuspSet (U inner) ⊂ D.cuspSet (U outer) := by
  classical
  constructor
  · intro hi
    have hneq : inner ≠ outer := by
      rintro rfl
      have hEnds := (Finset.mem_filter.mp hi).2
      have hcross := side_crossing D inner (U inner) (hside inner)
      unfold Xor at hcross
      tauto
    have hsub := side_subset_of_internal_edge D root inner outer (U inner) (U outer)
      (hside inner) (hside outer) (hroot inner) (hroot outer) hi
    exact strict_cusp_subset_of_planar_side_subset D hstable inner outer (U inner) (U outer)
      (hside inner) (hgen inner) (hside outer) (hgen outer) (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, distinct_sides_ne D inner outer (U inner) (U outer)
          (hside inner) (hside outer) hneq⟩)
  · intro hsub
    have hneq : inner ≠ outer := by
      rintro rfl
      exact (Finset.ssubset_iff_subset_ne.mp hsub).2 rfl
    by_contra hn
    have he := side_mem_iff_of_ne D outer inner (U outer) (hside outer) hneq
    have havoid : D.edgeVertex (inner, 0) ∉ U outer := by
      intro hin
      exact hn (Finset.mem_filter.mpr ⟨mem_univ _, hin, he.mp hin⟩)
    have hcard : 0 < (D.cuspSet (U inner)).card := by
      have hs := LogCuspBudget.planar_side_vertex_budget D hstable inner (U inner)
        (hside inner) (hgen inner)
      have hnonempty := Finset.card_pos.mpr (hside inner).1
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
    have hjO : D.cuspVertex j ∈ U outer :=
      (Finset.mem_filter.mp ((Finset.ssubset_iff_subset_ne.mp hsub).1 hj)).2
    have hjI : D.cuspVertex j ∈ U inner := (Finset.mem_filter.mp hj).2
    have hrev : D.cuspSet (U outer) ⊆ D.cuspSet (U inner) := by
      intro a ha
      have hvO : D.cuspVertex a ∈ U outer := (Finset.mem_filter.mp ha).2
      have hpath := (hside outer).2.2.2.1.2 (D.cuspVertex j) hjO (D.cuspVertex a) hvO
      exact Finset.mem_filter.mpr ⟨mem_univ _,
        (side_mem_iff_along_avoiding D inner (U inner) (U outer) (hside inner)
          (.inl havoid) hpath).mp hjI⟩
    exact (Finset.ssubset_iff_subset_ne.mp hsub).2
      (Finset.Subset.antisymm ((Finset.ssubset_iff_subset_ne.mp hsub).1) hrev)

/-- The one outer slot and both internal slots account for the full removed
area on a side of the cut. -/
theorem planar_side_slot_sum (e : Fin k) (S : Finset (Fin D.components)) (hS : D.IsSide e S)
    (cost : Fin k → ℝ) :
    (∑ v ∈ S, ∑ s : {s : Fin k × Fin 2 // D.edgeVertex s = v}, cost s.val.1) =
      cost e + 2 * ∑ f ∈ D.internalEdges S, cost f := by
  classical
  let weighted (s : Fin k × Fin 2) := if D.edgeVertex s ∈ S then cost s.1 else 0
  have hinter :
      (∑ v ∈ S, ∑ s : {s : Fin k × Fin 2 // D.edgeVertex s = v}, cost s.val.1) =
        ∑ s, weighted s := by
    rw [← Fintype.sum_fiberwise D.edgeVertex weighted]
    calc
      _ = ∑ v, if v ∈ S then (∑ s : {s : Fin k × Fin 2 // D.edgeVertex s = v}, cost s.val.1)
          else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : v ∈ S
        · rw [ite_eq_left hv]
          apply Finset.sum_congr rfl
          intro x _
          dsimp only [weighted]
          rw [show D.edgeVertex x.val = v from x.property, ite_eq_left hv]
        · rw [ite_eq_right hv]
          symm
          apply Finset.sum_eq_zero
          intro x _
          dsimp only [weighted]
          rw [show D.edgeVertex x.val = v from x.property, ite_eq_right hv]
  have hslot (f : Fin k) : (∑ i : Fin 2, weighted (f, i)) =
      (if f = e then cost f else 0) + (if f ∈ D.internalEdges S then 2 * cost f else 0) := by
    rw [Fin.sum_univ_two]
    dsimp only [weighted, Prod.fst]
    by_cases hfe : f = e
    · subst f
      have hx := side_crossing D e S hS
      unfold Xor at hx
      rcases hx with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;>
        simp [MulticurveCutData.internalEdges, h₀, h₁]
    · have hh := side_mem_iff_of_ne D e f S hS hfe
      by_cases hin : D.edgeVertex (f, 0) ∈ S
      · simp [MulticurveCutData.internalEdges, hfe, hin, hh.mp hin, two_mul]
      · simp [MulticurveCutData.internalEdges, hfe, hin, mt hh.mpr hin]
  rw [hinter, Fintype.sum_prod_type]
  simp_rw [hslot]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]

end CutTree

universe u v w z
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}

/-- The trimmed planar cap mass uses only the original primitive family,
its marked cusp subsets and its physical lengths. -/
def trimmedCapMassFromPrimitives (H : HyperbolicCurveGeometry.{u, v, w} G)
    {g n : ℕ} {X : G.Moduli g n (fun _ => 0)}
    (F : Finset (H.Primitive g n X)) (b : ℝ) (outer : H.Primitive g n X) : ℝ :=
  match H.planarSide outer with
  | none => 0
  | some S => 2 * Real.pi * ((S.card : ℝ) - 1) - (Real.sqrt (b ^ 2 - H.length outer ^ 2) +
      2 * ∑ inner ∈ F.filter (fun j => ∃ S', H.planarSide j = some S' ∧ S' ⊂ S),
        Real.sqrt (b ^ 2 - H.length inner ^ 2))

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget

variable (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance trimmedPrimitivesDiscrete : DiscreteTopology l.group :=
  source_lift_discrete (B).surface l
local instance trimmedPrimitivesFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)

open Classical in
/-- The length formula is intrinsic to the complete waist family. In
particular it uses no ordering of the actual complete cut. -/
theorem original_native_planar_trimmed_branch_mass_eq_primitives
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (U : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (U i)) (hgen : ∀ i, (T.cut o).SideGenus (U i) 0)
    (root : Fin (T.cut o).components) (hroot : ∀ i, root ∉ U i)
    (hlabel : ∀ i, H.planarSide (κ i) = some ((T.cut o).cuspSet (U i)))
    (b : ℝ) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hlen : ∀ j, H.length (κ j) < b) (e : Fin k) :
    nativeSideMass A T AC o X κ l p (U e) (actualTrimmedAmbient l.group F b) =
      trimmedCapMassFromPrimitives H (Finset.univ.image κ) b (κ e) := by
  classical
  let D := T.cut o
  let c (j : Fin k) := Real.sqrt (b ^ 2 - H.length (κ j) ^ 2)
  let S := D.cuspSet (U e)
  have hfilt : (D.internalEdges (U e)).image κ = (Finset.univ.image κ).filter
      (fun j => ∃ S', H.planarSide j = some S' ∧ S' ⊂ S) := by
    ext d
    constructor
    · rintro hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem κ (Finset.mem_univ _),
        ⟨D.cuspSet (U j), hlabel j, (internal_edge_iff_strict_nested_cusps D U hside hgen
          (T.cut_stable o) root hroot j e).mp hj⟩⟩
    · rintro hd
      obtain ⟨hj, J, hJ, hstrict⟩ := Finset.mem_filter.mp hd
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
      have heq := Option.some.inj ((hlabel j).symm.trans hJ)
      exact Finset.mem_image_of_mem κ ((internal_edge_iff_strict_nested_cusps D U hside hgen
        (T.cut_stable o) root hroot j e).mpr (heq.symm ▸ hstrict))
  have hsum :
      (∑ j ∈ (Finset.univ.image κ).filter
        (fun d => ∃ S', H.planarSide d = some S' ∧ S' ⊂ S),
        Real.sqrt (b ^ 2 - H.length j ^ 2)) = ∑ j ∈ D.internalEdges (U e), c j := by
    rw [← hfilt, Finset.sum_image]
    exact fun j _ i _ heq => T.orbit_injective o X κ hκ heq
  rw [original_native_planar_trimmed_branch_mass_eq_lengths A T AC Cuts o X κ hκ l
    p hp hY e (U e) (hside e) (hgen e) b hsmall hlen]
  unfold planarBranchTrimmedMassFromLengths trimmedCapMassFromPrimitives
  have houter : H.planarSide (κ e) = some S := hlabel e
  rw [houter]
  exact congrArg (fun x : ℝ => 2 * Real.pi * ((S.card : ℝ) - 1) - x)
    ((planar_side_slot_sum D e (U e) (hside e) c).trans
      (congrArg (fun x : ℝ => c e + 2 * x) hsum.symm))

end WP.V5.Stage1.PruningTrimmedLengths
