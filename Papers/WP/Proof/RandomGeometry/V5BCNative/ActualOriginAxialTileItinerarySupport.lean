import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialTilePeriodDomain

/-! Every actual tile crossing the open cuff period occurs exactly once
in the ordered finite physical strip. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicGaussBonnet

private theorem real_between_consecutive_breaks {m : ℕ} (p : Fin (m + 2) → ℝ)
    (r : ℝ) (hr : p 0 < r ∧ r < p (Fin.last (m + 1)))
    (hn : r ∉ range p) :
    ∃ k : Fin (m + 1), r ∈ Ioo (p k.castSucc) (p k.succ) := by
  classical
  let L := Finset.univ.filter fun j : Fin (m + 2) => p j < r
  have hL : L.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr.1⟩⟩
  let j := L.max' hL
  have hj : p j < r := (Finset.mem_filter.mp (Finset.max'_mem L hL)).2
  have hne : j ≠ Fin.last (m + 1) := fun h => hr.2.not_gt (h ▸ hj)
  have hlt : j.val < m + 1 := by
    have h₀ := j.isLt
    have h₁ : j.val ≠ m + 1 := fun h => hne (Fin.ext h)
    omega
  let k : Fin (m + 1) := ⟨j.val,hlt⟩
  have hjk : k.castSucc = j := Fin.ext rfl
  refine ⟨k,hjk.symm ▸ hj,?_⟩
  by_contra! h
  have hStrict : p k.succ < r := lt_of_le_of_ne h (fun he => hn ⟨k.succ,he⟩)
  have hLe := Finset.le_max' L k.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hStrict⟩)
  change j.val+1 ≤ j.val at hLe
  omega

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginLiftedFanCell S i

/-- The physical itinerary lists precisely the actual lifted triangles
meeting the open cuff period by their interiors. Convexity excludes
duplicate visits to the same original lifted tile. -/
theorem actual_origin_axial_period_itinerary_exact_tile_support
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (a : ℝ) :
    let B := Classification.conjugator _ hγ
    let L := translationLength (γ : SL(2, ℝ))
    ∃ (N : ℕ) (p : Fin (N + 2) → ℝ) (t : Fin (N + 1) → Cell),
      StrictMono p ∧ p 0 = a ∧ p (Fin.last (N + 1)) = a+L ∧
      Function.Injective t ∧
      (∀ r ∈ Ioo a (a+L),
        (∃ s : ActualOriginLiftedDirectedSide S i, ActualOriginAxialSideCrosses S i B s r) ↔
          r ∈ range p) ∧
      (∀ j : Fin (N + 1), ∀ r ∈ Ioo (p j.castSucc) (p j.succ),
        klein (B • axis r) ∈ interior (actualOriginLiftedFanTriangle S i (t j))) ∧
      (∀ z : Cell, z ∈ range t ↔ ∃ r ∈ Ioo a (a+L),
        klein (B • axis r) ∈ interior (actualOriginLiftedFanTriangle S i z)) ∧
      ∀ j : Fin N, ActualOriginLiftedFanStep S i (t j.castSucc) (t j.succ) := by
  intro B L
  obtain ⟨N,p,t,hp,hA,hB,hCross,hInside,hSteps⟩ :=
    actual_origin_hyperbolic_period_crossing_itinerary S i hf γ hγ a
  have hSub (j : Fin (N + 1)) : Ioo (p j.castSucc) (p j.succ) ⊆ Ioo a (a+L) := by
    intro r hr
    have hL : a ≤ p j.castSucc := hA ▸ hp.monotone (Fin.zero_le _)
    have hR : p j.succ ≤ a+L := hB ▸ hp.monotone (Fin.le_last _)
    exact ⟨hL.trans_lt hr.1,hr.2.trans_le hR⟩
  have hPt (j : Fin (N + 1)) : (Ioo (p j.castSucc) (p j.succ)).Nonempty :=
    nonempty_Ioo.mpr (hp (show j.castSucc < j.succ by simp [Fin.lt_def]))
  refine ⟨N,p,t,hp,hA,hB,?_,hCross,hInside,?_,hSteps⟩
  · have hne {j k : Fin (N + 1)} (hjk : j < k) : t j ≠ t k := by
      intro he
      obtain ⟨u,hu⟩ := hPt j
      obtain ⟨v,hv⟩ := hPt k
      have hMid : j.succ ≤ k.castSucc := by
        change j.val+1 ≤ k.val
        exact Nat.succ_le_of_lt hjk
      have hUV : p j.succ < v := (hp.monotone hMid).trans_lt hv.1
      have hBoundary : p j.succ ∈ Ioo a (a+L) :=
        ⟨(hSub j hu).1.trans hu.2,hUV.trans (hSub k hv).2⟩
      obtain ⟨s,hs⟩ := (hCross _ hBoundary).mpr ⟨j.succ,rfl⟩
      let J := {r : ℝ | klein (B • axis r) ∈ interior (actualOriginLiftedFanTriangle S i (t j))}
      have hJ : Convex ℝ J := actual_origin_axial_tile_parameters_convex S i B (t j)
      have hU : u ∈ J := hInside j u hu
      have hV : v ∈ J := by
        change klein (B • axis v) ∈ interior (actualOriginLiftedFanTriangle S i (t j))
        rw [he]
        exact hInside k v hv
      have hC : p j.succ ∈ J := hJ.segment_subset hU hV (by
        rw [segment_eq_uIcc,uIcc_of_le (hu.2.trans hUV).le]
        exact ⟨hu.2.le,hUV.le⟩)
      exact actual_origin_axial_side_crossing_not_in_any_interior S i B s _ hs (t j) hC
    intro j k he
    rcases lt_trichotomy j k with h | h | h
    · exact (hne h he).elim
    · exact h
    · exact (hne h he.symm).elim
  · intro z
    constructor
    · rintro ⟨j,rfl⟩
      obtain ⟨u,hu⟩ := hPt j
      exact ⟨u,hSub j hu,hInside j u hu⟩
    · rintro ⟨u,hu,hInt⟩
      have hn : u ∉ range p := by
        intro he
        obtain ⟨s,hs⟩ := (hCross u hu).mpr he
        exact actual_origin_axial_side_crossing_not_in_any_interior S i B s u hs z hInt
      obtain ⟨j,hj⟩ := real_between_consecutive_breaks p u
        ⟨hA.symm ▸ hu.1,hB.symm ▸ hu.2⟩ hn
      have hZ : t j = z := by
        by_contra hne
        exact Set.disjoint_left.mp (actual_origin_lifted_fan_interiors_pairwise S i hne)
          (hInside j u hj) hInt
      exact ⟨j,hZ⟩

end WP.V5.Brownian.BC
