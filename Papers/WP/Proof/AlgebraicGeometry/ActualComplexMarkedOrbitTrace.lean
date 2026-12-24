import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedOrbitCutoffs

/-! The finite sum over all actual arrows including each automorphism separately. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable {i j : Index Y} {x y : Model d} {N : ℕ}

def mass (R : P.Pairs) (u : Cutoff P) (i : Index Y) :=
  trace R i u.target u.support (fun a => u.weight a.1)

variable (R : P.Pairs) (u : Cutoff P)

theorem mass_smooth (i : Index Y) : ContDiffOn ℝ ∞ (mass R u i) (P i).coordinates.domain := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  apply trace_smooth hz u.compact u.inside _ (fun a => u.supported _)
  intro a
  have h : ContDiffAt ℝ ∞ (fun t => (branch hz u.inside a t).1) z :=
    ((germ hz u.inside a).analytic.restrictScalars (𝕜 := ℝ)).contDiffAt
  exact u.smooth.contDiffAt.comp z h

theorem mass_sheets (hx : x ∈ (P i).coordinates.domain) :
    mass R u i x = ∑ᶠ a : P.Sheets i u.target x u.support, u.weight a.1.val := by
  unfold mass trace
  symm
  exact finsum_eq_of_bijective (sheetEquiv R hx u.inside) (Equiv.bijective _) (fun _ => rfl)

theorem mass_invariant (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (P j).coordinates.domain)
    (a : P.curve i x ⟶ P.curve j y) : mass R u i x = mass R u j y := by
  rw [mass_sheets R u hx, mass_sheets R u hy]
  symm
  exact finsum_eq_of_bijective (precompose a u) (Equiv.bijective _) (fun _ => rfl)

namespace FiniteCover

variable (U : FiniteCover P N)

def total (i : Index Y) (z : Model d) : ℝ := ∑ k, mass R (U.piece k) i z

theorem positive (hx : x ∈ (P i).coordinates.domain) : 0 < U.total R i x := by
  obtain ⟨k,a,ha⟩ := U.covers i x hx
  refine Finset.sum_pos' ?_ ⟨k,Finset.mem_univ _,?_⟩
  · intro b _
    let v := U.piece b
    let _ := fibre_finite R hx v.compact v.inside
    let _ := Fintype.ofFinite (Fibre R i v.target x v.support)
    rw [mass,trace,finsum_eq_sum_of_fintype]
    exact Finset.sum_nonneg fun _ _ => v.nonneg _
  · let v := U.piece k
    let _ := fibre_finite R hx v.compact v.inside
    let _ := Fintype.ofFinite (Fibre R i v.target x v.support)
    rw [mass,trace,finsum_eq_sum_of_fintype]
    exact Finset.sum_pos' (fun _ _ => v.nonneg _) ⟨toFibre R hx v.inside a, Finset.mem_univ _, ha⟩

theorem invariant (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (P j).coordinates.domain)
    (a : P.curve i x ⟶ P.curve j y) : U.total R i x = U.total R j y :=
  Finset.sum_congr rfl (fun _ _ => mass_invariant R _ hx hy a)

def normalized (k : Fin N) : Cutoff P :=
  let v := U.piece k
  { v with
    weight := fun z => v.weight z / U.total R v.target z
    smooth := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ v.support
      · have ht : ContDiffAt ℝ ∞ (U.total R v.target) z := ContDiffAt.sum fun b _ =>
          (mass_smooth R (U.piece b) v.target).contDiffAt
            ((P v.target).coordinates.isOpen.mem_nhds (v.inside hz))
        exact v.smooth.contDiffAt.div ht (U.positive R (v.inside hz)).ne'
      · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        filter_upwards [v.compact.isClosed.isOpen_compl.mem_nhds hz] with w hw
        simp only [show v.weight w = 0 from
          Classical.byContradiction (fun e => hw (v.supported _ e)), zero_div]
    nonneg := by
      intro z
      by_cases hz : v.weight z = 0
      · rw [hz,zero_div]
      exact div_nonneg (v.nonneg _) (U.positive R (v.inside (v.supported _ hz))).le
    supported := fun z hz => v.supported z (fun e => hz (by rw [e,zero_div])) }

theorem partition (hx : x ∈ (P i).coordinates.domain) :
    ∑ k, mass R (U.normalized R k) i x = 1 := by
  rw [← div_self (U.positive R hx).ne']
  conv_rhs => lhs; unfold total
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mass_sheets R _ hx, mass_sheets R _ hx, div_eq_mul_inv, finsum_mul]
  let v := U.piece k
  change (∑ᶠ a : P.Sheets i v.target x v.support, v.weight a.1.val / U.total R v.target a.1.val) = _
  refine finsum_congr fun a => ?_
  rw [U.invariant R hx (v.inside a.1.property) a.2,div_eq_mul_inv]

end FiniteCover

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
