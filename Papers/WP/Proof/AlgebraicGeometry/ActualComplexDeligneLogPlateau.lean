import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLogCorrection

/-! Compute the logarithmic correction on the constant part of a bump. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

open Moving.FibreIntegral.Relative

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {i j : Index Y} {x y : Model d}
    [∀ i, LocallyOfFiniteType (Y i).ground] {l : Fin n}
    (m : Hermitian.Metric (line R l)) (u : Cutoff P)

namespace LogCorrection

theorem log_change {w : Point (R i j).W} (hx : x ∈ (P i).coordinates.domain)
    (hy : y ∈ (P j).coordinates.domain)
    (hl : w ≫ (R i j).span.left = (P i).coordinates.point x)
    (hr : w ≫ (R i j).span.right = (P j).coordinates.point y) :
    Real.log (m.normSq j y) =
      Real.log (m.normSq i x) - Real.log (Complex.normSq (factor R i j l w)) := by
  let a : Arrow R := ⟨i,j,x,y,w,hx,hy,hl,hr⟩
  have hh : x ∈ (diagram R).overlap a := a.branch.center
  have he : m.normSq i x = Complex.normSq ((line R l).changeFrame a x) *
      m.normSq j (a.branch.change x) := m.compatible a x hh
  have hf : (line R l).changeFrame a x = factor R i j l (a.branch.point x) :=
    (marked R).changeFrame_eq l (frames R l) a hh
  have hy' : a.branch.change x = y := a.branch.maps_center
  have hw : a.branch.point x = w := a.branch.at_center
  rw [hf,hw,hy'] at he
  rw [he, Real.log_mul (Complex.normSq_pos.mpr (factor_nonzero R i j l w)).ne'
    (m.positive j y hy).ne', add_sub_cancel_left]

variable (hx : x ∈ (P i).coordinates.domain)
    [Fintype (Fibre R i u.target x u.support)]

local notation "A" => Fibre R i u.target x u.support

omit [∀ i, LocallyOfFiniteType (Y i).ground] in
theorem plateau_mass (hb : ∀ a : (A), ∀ᶠ w in 𝓝 a.val.1, u.weight w = 1) :
    mass R u i x = (Fintype.card (A) : ℝ) := by
  rw [mass,trace,finsum_eq_sum_of_fintype]
  have h (a : (A)) : u.weight a.val.1 = 1 := (hb a).self_of_nhds
  simp [h]

theorem plateau (hb : ∀ a : (A), ∀ᶠ w in 𝓝 a.val.1, u.weight w = 1) :
    ∀ᶠ z in 𝓝 x, adjust m u i z = ∑ a : (A),
      (Real.log (m.normSq i z) -
        Real.log (Complex.normSq (factor R i u.target l (branch hx u.inside a z).2))) := by
  let f (a : Values R i u.target) := u.weight a.1 * Real.log (m.normSq u.target a.1)
  have he := trace_local hx u.compact u.inside f
    (fun _ ha => u.supported _ (left_ne_zero_of_mul ha))
  have ha : ∀ᶠ z in 𝓝 x, ∀ a : (A),
      f (branch hx u.inside a z) = Real.log (m.normSq i z) -
        Real.log (Complex.normSq (factor R i u.target l (branch hx u.inside a z).2)) := by
    apply eventually_all.mpr
    intro a
    let G := germ hx u.inside a
    filter_upwards [G.tends.eventually (hb a),G.lift.projects,G.side] with z hz hr hs
    have hv : u.weight (branch hx u.inside a z).1 = 1 := hz
    unfold f
    rw [hv,one_mul]
    exact log_change m hs.1 hs.2.1 hr hs.2.2
  filter_upwards [he,ha] with z hz hz'
  rw [finsum_eq_sum_of_fintype] at hz
  exact hz.trans (Finset.sum_congr rfl fun a _ => hz' a)

end LogCorrection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
