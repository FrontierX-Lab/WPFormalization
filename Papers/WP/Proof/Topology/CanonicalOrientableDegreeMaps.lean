import Papers.WP.Proof.Topology.PairedPolygonCircleMap
import Papers.WP.Proof.Topology.CanonicalOrientableNativeGraph
import Papers.WP.Proof.Geometry.ActualPairedDiskClassification
import Hatcher.Circle.FundamentalGroup

/-! Circle degree maps for the literal canonical pants and one-ended torus. -/

noncomputable section

open scoped BigOperators
open WP.Topology.StandardPolygonDisk WP.Topology.PartialMatchingClassification
open LeanEval.Topology.ClassificationOfSurfaces

namespace WP.Topology.CanonicalOrientableBoundary

/-- The standard matching quotient is the paired disk on the same sides. -/
private def matchingToPairedDisk {n : ℕ} (M : FiniteSideMatching n) :
    Quot M.relation ≃ₜ PairedDisk n (Finset.univ.filter (fun i => M.mate i ≠ i)) M.mate :=
  Homeomorph.Quot.congrRight fun x y => by
    constructor
    · rintro ⟨i,hi,t,hx,hy⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,t,
        (standardDiskArc_eq_matchingArc M i t).symm ▸ hx,
        (standardDiskArc_eq_matchingArc M (M.mate i) (unitInterval.symm t)).symm ▸ hy⟩
    · rintro ⟨i,hi,t,hx,hy⟩
      exact ⟨i,(Finset.mem_filter.mp hi).2,t,
        (standardDiskArc_eq_matchingArc M i t) ▸ hx,
        (standardDiskArc_eq_matchingArc M (M.mate i) (unitInterval.symm t)) ▸ hy⟩

private theorem orientable_exists_degree_map (p b : ℕ) (c : Corner p b → ℤ)
    (hSum : ∑ i, c i = 0)
    (hPair : ∀ i, (matching p b).mate i ≠ i → c ((matching p b).mate i) = -c i) :
    ∃ F : C(Quot (OrientableRel p b), Circle), ∀ i t,
      F (Quot.mk (OrientableRel p b) ((matching p b).arc i t)) =
        Hatcher.Circle.expMap ((c i : ℝ) * t.val) := by
  let M := matching p b
  let S := Finset.univ.filter (fun i => M.mate i ≠ i)
  obtain ⟨F,hF⟩ := pairedDisk_exists_prescribed_side_circle_map _ S M.mate c hSum
    (fun i hi => hPair i (Finset.mem_filter.mp hi).2)
  let e := (matchingBenchmarkHomeomorph p b).symm.trans (matchingToPairedDisk M)
  let h := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  refine ⟨⟨h ∘ F ∘ e,h.continuous.comp (F.continuous.comp e.continuous)⟩,?_⟩
  intro i t
  change h (F (e (Quot.mk (OrientableRel p b) (M.arc i t)))) = _
  have hz : e (Quot.mk (OrientableRel p b) (M.arc i t)) =
      Quot.mk (pairedDiskRelation _ S M.mate) (M.arc i t) := by
    change matchingToPairedDisk M ((matchingBenchmarkHomeomorph p b).symm
      (Quot.mk (OrientableRel p b) (M.arc i t))) = _
    rw [←matchingBenchmarkHomeomorph_mk,Homeomorph.symm_apply_apply]
    rfl
  rw [hz,←standardDiskArc_eq_matchingArc M,hF]
  change AddCircle.homeomorphCircle one_ne_zero
    (((c i : ℝ) * t.val : ℝ) : AddCircle (1 : ℝ)) = _
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one,
    Hatcher.Circle.expMap_apply]

private def pantsSideDegrees (k : Fin 2) : Corner 0 3 → ℤ :=
  (![![0,1,0,0,0,0,0,-1,0],![0,0,0,0,1,0,0,-1,0]] : Fin 2 → Fin 9 → ℤ) k

/-- The two literal circle maps read the two independent free cuffs of
the standard pants. The third goes once around with the opposite sign. -/
theorem canonical_pants_boundary_degree_map (k : Fin 2) :
    ∃ F : C(Quot (OrientableRel 0 3), Circle), ∀ (j : Fin 3) (t : unitInterval),
      F (freeArc 0 3 j t) =
        Hatcher.Circle.expMap
          ((((![![1,0,-1],![0,1,-1]] : Fin 2 → Fin 3 → ℤ) k j : ℤ) : ℝ) * t.val) := by
  obtain ⟨F,hF⟩ := orientable_exists_degree_map 0 3 (pantsSideDegrees k) (by
      fin_cases k <;> decide) (by
      intro i hi
      fin_cases k <;> fin_cases i <;> first | exact (hi rfl).elim | decide)
  refine ⟨F,fun j t => ?_⟩
  rw [freeArc,hF]
  have hEq : pantsSideDegrees k (B 0 3 j 1) =
      (![![1,0,-1],![0,1,-1]] : Fin 2 → Fin 3 → ℤ) k j := by
    fin_cases k <;> fin_cases j <;> rfl
  rw [hEq]

private def torusSideDegrees (k : Fin 2) : Corner 1 1 → ℤ :=
  (![![1,0,-1,0,0,0,0],![0,1,0,-1,0,0,0]] : Fin 2 → Fin 7 → ℤ) k

/-- The two actual handle parameters of the one-ended torus give the two
coordinate circle maps, and both send the physical boundary to one. -/
theorem canonical_torus_handle_degree_map (k : Fin 2) :
    ∃ F : C(Quot (OrientableRel 1 1), Circle),
      (∀ (t : unitInterval), F (freeArc 1 1 0 t) = 1) ∧
      ∀ (j : Fin 2) (t : unitInterval),
        F (Quot.mk (OrientableRel 1 1)
          ((matching 1 1).arc (H 1 1 0 (Fin.castLE (by decide : 2 ≤ 4) j)) t)) =
            Hatcher.Circle.expMap ((if k = j then t.val else 0) : ℝ) := by
  obtain ⟨F,hF⟩ := orientable_exists_degree_map 1 1 (torusSideDegrees k) (by
      fin_cases k <;> decide) (by
      intro i hi
      fin_cases k <;> fin_cases i <;> first | exact (hi rfl).elim | decide)
  refine ⟨F,fun t => ?_,fun j t => ?_⟩
  · rw [freeArc,hF]
    have hEq : torusSideDegrees k (B 1 1 0 1) = 0 := by fin_cases k <;> rfl
    rw [hEq,Int.cast_zero,zero_mul,Hatcher.Circle.expMap_zero]
  · rw [hF]
    have hEq : torusSideDegrees k (H 1 1 0 (Fin.castLE (by decide : 2 ≤ 4) j)) =
        (if k = j then 1 else 0) := by fin_cases k <;> fin_cases j <;> rfl
    rw [hEq]
    split_ifs <;> simp

end WP.Topology.CanonicalOrientableBoundary
