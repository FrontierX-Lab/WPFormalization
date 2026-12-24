import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLocalSymbol

/-! Glue the adjusted fibre energies on arbitrarily small neighbourhoods.
The resulting metric is defined on the full original determinant atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {g n d u v : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {k : DetFrames P}
    {i j : Index Y} {x y : Model d}

structure Localized (W : Windows k) where
  value : ∀ i x, x ∈ (P i).coordinates.domain → Model d → ℝ
  smooth : ∀ i x hx, ContDiffOn ℝ ∞ (value i x hx) (W.patch i x hx).domain
  compare : ∀ i j x y hx hy z w hz hw (a : P.curve i z ⟶ P.curve j w),
    Related ((W.patch i x hx).data z hz) ((W.patch j y hy).data w hw) a
      (value i x hx z) (value j y hy w)

namespace Localized

variable {W : Windows k} (T : Localized W)

def weight (i : Index Y) (x : Model d) (hx : x ∈ (P i).coordinates.domain) (z : Model d) :=
  Real.exp (T.value i x hx z) / Complex.normSq ((W.patch i x hx).coeff z)

def normSq (i : Index Y) (x : Model d) : ℝ := by
  classical
  exact if hx : x ∈ (P i).coordinates.domain then T.weight i x hx x else 1

theorem eq_on (hx : x ∈ (P i).coordinates.domain)
    {z} (hz : z ∈ (W.patch i x hx).domain) :
    T.normSq i z = T.weight i x hx z := by
  have hd := (W.patch i x hx).inside hz
  have hs := W.contains i z hd
  rw [normSq, dite_eq_left hd, weight, weight, (W.patch i z hd).value _ hs,
    (W.patch i x hx).value _ hz]
  exact (T.compare i i z x hd hx z z hs hz (𝟙 _)).same

theorem pos (hx : x ∈ (P i).coordinates.domain) : 0 < T.normSq i x := by
  rw [T.eq_on hx (W.contains i x hx)]
  exact div_pos (Real.exp_pos _) (Complex.normSq_pos.mpr
    ((W.patch i x hx).nonzero (W.contains i x hx)))

theorem smoothAt (hx : x ∈ (P i).coordinates.domain) :
    ContDiffAt ℝ ∞ (T.normSq i) x := by
  have hm := (W.patch i x hx).isOpen.mem_nhds (W.contains i x hx)
  have h : ContDiffAt ℝ ∞ ((W.patch i x hx).coeff) x :=
    (((W.patch i x hx).analytic _ (W.contains i x hx)).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun y => Complex.normSq ((W.patch i x hx).coeff y)) x := by
    simp only [Complex.normSq_eq_norm_sq]
    exact h.norm_sq ℂ
  have h₀ := (Complex.normSq_pos.mpr ((W.patch i x hx).nonzero (W.contains i x hx))).ne'
  apply ((((T.smooth i x hx).contDiffAt hm).exp).div hs h₀).congr_of_eventuallyEq
  filter_upwards [hm] with z hz
  exact T.eq_on hx hz

theorem overlap (b : Arrow R) (hx : x ∈ (diagram R).overlap b) :
    T.normSq b.i x = Complex.normSq ((detLine R k).changeFrame b x) *
      T.normSq b.j ((diagram R).arrow b x) := by
  have h₁ := b.branch.source hx
  have h₂ := b.branch.target (b.branch.change.map_source hx)
  obtain ⟨e, he⟩ := exists_iso_of_point h₁ h₂ (b.branch.left x hx) (b.branch.right x hx)
  have hu := W.contains _ _ h₁
  have hv := W.contains _ _ h₂
  change T.normSq b.i x = Complex.normSq ((detLine R k).changeFrame b x) *
    T.normSq b.j (b.branch.change x)
  rw [T.eq_on h₁ hu, T.eq_on h₂ hv, weight, weight,
    (W.patch _ _ h₁).value _ hu, (W.patch _ _ h₂).value _ hv]
  have ht := (T.compare _ _ _ _ h₁ h₂ _ _ hu hv e).adjusted
  rw [← detFactor_point h₁ h₂ e k he] at ht
  exact ht

def metric (R : P.Pairs) : Hermitian.Metric (detLine R k) where
  normSq := T.normSq
  positive _ _ hx := T.pos hx
  smooth _ _ hx := (T.smoothAt hx).contDiffWithinAt
  compatible b _ hx := T.overlap b hx

end Localized

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
