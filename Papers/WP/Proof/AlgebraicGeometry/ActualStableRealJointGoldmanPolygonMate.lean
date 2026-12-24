import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPolygonDisk

/-! Oppositely identified sides cancel in the abelianization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open FundamentalGroup Set
open LeanEval.Topology.ClassificationOfSurfaces

namespace WP.Topology.CanonicalOrientableBoundary

open SurfaceCellComplex NormalForm
open WP.Topology.PartialMatchingClassification
open _root_.Topology UniformMatching

variable {p b : ℕ} {v : Quot (OrientableRel p b)}
local notation "X₀" => Quot (OrientableRel p b)
local notation "C₀" => Corner p b
local notation "D₀" => Complex.ClosedUnitDisc

theorem reverse_edge_product (r : ∀ y, Path v y) (i : C₀) (hi : mate p b i ≠ i) :
    edgeClass r (projectedEdge i) * edgeClass r (projectedEdge (mate p b i)) = 1 := by
  have h : edgeClass r (projectedEdge (mate p b i)) = edgeClass r (projectedEdge i).symm := by
    apply edge_change
    intro t
    change matchingBenchmarkHomeomorph p b (Quot.mk _ ((matching p b).arc (mate p b i) t)) =
      matchingBenchmarkHomeomorph p b (Quot.mk _ ((matching p b).arc i (unitInterval.symm t)))
    apply congrArg (matchingBenchmarkHomeomorph p b)
    apply Quot.sound
    exact ⟨mate p b i, fun h => hi ((mate_involutive p b i).symm.trans h).symm,
      t, rfl, by rw [show (matching p b).mate (mate p b i) = i from mate_involutive p b i]⟩
  rw [h, edge_reverse]

theorem fixed_side (i : C₀) :
    mate p b i = i ↔ ∃ j : Fin b, B p b j 1 = i := by
  constructor
  · intro he
    have hv := congrArg Fin.val he
    rcases corner_decomposition p b i with ⟨k, n, rfl⟩ | ⟨j, n, rfl⟩
    · simp only [mate_H, H, orientableHandlePosition_val] at hv
      fin_cases n <;> norm_num at hv
    refine ⟨j, ?_⟩
    simp only [mate_B, B, orientableBoundaryPosition_val] at hv
    fin_cases n <;> first | rfl | norm_num at hv
  rintro ⟨j, rfl⟩
  rw [mate_B]
  rfl

theorem free_edge_product (r : ∀ y, Path v y) :
    ∏ j : Fin b, edgeClass r (projectedEdge (B p b j 1)) = 1 := by
  let f (i : C₀) := edgeClass r (projectedEdge i)
  let t := Finset.univ.filter fun i : C₀ => mate p b i = i
  have ht : (∏ i ∈ t, f i) = 1 := by
    have hs := Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
      (fun i : C₀ => mate p b i = i) f
    rw [show (∏ i : C₀, f i) = 1 from all_edge_product r] at hs
    have hu : (∏ i ∈ Finset.univ.filter (fun i : C₀ => ¬ mate p b i = i), f i) = 1 := by
      apply Finset.prod_involution (fun i _ => mate p b i)
      · exact fun i hi => reverse_edge_product r i (Finset.mem_filter.mp hi).2
      · exact fun _ hi _ => (Finset.mem_filter.mp hi).2
      · exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun hh => (Finset.mem_filter.mp hi).2 ((mate_involutive p b).injective hh)⟩
      exact fun i _ => mate_involutive p b i
    rw [hu, mul_one] at hs
    exact hs
  refine Eq.trans ?_ ht
  refine Finset.prod_bij (fun j _ => B p b j 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(fixed_side _).mpr ⟨j,rfl⟩⟩
  · intro j _ k _ he
    have hv := congrArg Fin.val he
    simp only [B, orientableBoundaryPosition_val] at hv
    exact Fin.ext (by omega)
  intro i hi
  obtain ⟨j, hj⟩ := (fixed_side i).mp (Finset.mem_filter.mp hi).2
  exact ⟨j, Finset.mem_univ _, hj⟩

end WP.Topology.CanonicalOrientableBoundary
