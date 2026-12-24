import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedCover

/-! Weights in the rigid four-point atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked

open ComplexEtale Pieces
variable {i j : Index copies} {x y : Model 1}


local notation "first" => label 0
variable (R : system.Pairs)

theorem unique_mass (u : Cutoff system) (hx : x ∈ (system u.target).coordinates.domain)
    (hp : u.weight x ≠ 0) : mass R u u.target x = u.weight x := by
  classical
  let _ := finite_sheets u R hx
  let _ := Fintype.ofFinite (system.Sheets u.target u.target x u.support)
  let z : system.Sheets u.target u.target x u.support := ⟨⟨x,u.supported x hp⟩,𝟙 _⟩
  rw [mass_sheets R u hx,finsum_eq_sum_of_fintype,Finset.sum_eq_single_of_mem z
    (Finset.mem_univ _)]
  rintro ⟨⟨y,hy⟩,a⟩ _ ha
  have e := coordinate_unique (i := u.target) (j := u.target) rfl hx (u.inside hy) a
  subst y
  have he : a = 𝟙 _ := (rigid _ _ _ _).elim _ _
  subst a
  exact False.elim (ha rfl)

theorem normalized_weight_le {N : ℕ} (U : FiniteCover system N)
    (k : Fin N) (x : Model 1) : (U.normalized R k).weight x ≤ 1 := by
  classical
  let u := U.piece k
  by_cases hx : x ∈ (system u.target).coordinates.domain
  case neg =>
    have he : (U.normalized R k).weight x = 0 := by
      by_contra e
      exact hx ((U.normalized R k).inside ((U.normalized R k).supported _ e))
    rw [he]
    exact zero_le_one
  change u.weight x / U.total R u.target x ≤ 1
  rw [div_le_iff₀ (U.positive R hx), one_mul]
  by_cases h : u.weight x = 0
  · rw [h]
    exact (U.positive R hx).le
  have hn (a : Fin N) : 0 ≤ mass R (U.piece a) u.target x := by
    rw [mass_sheets R _ hx]
    exact finsum_nonneg fun _ => (U.piece a).nonneg _
  refine le_trans ?_ (Finset.single_le_sum (f := fun a => mass R (U.piece a) u.target x)
    (fun a _ => hn a) (Finset.mem_univ k))
  let _ := finite_sheets u R hx
  let _ := Fintype.ofFinite (system.Sheets u.target u.target x u.support)
  let z : system.Sheets u.target u.target x u.support := ⟨⟨x, u.supported x h⟩, 𝟙 _⟩
  change u.weight x ≤ mass R u u.target x
  rw [mass_sheets R _ hx, finsum_eq_sum_of_fintype]
  exact Finset.single_le_sum (f := fun a => u.weight a.1.val) (fun _ _ => u.nonneg _)
    (Finset.mem_univ z)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
