import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedFibreBijection

/-! Composition of the actual marked isomorphisms reindexes all
contributions to a squared norm. The transition factor is therefore
exactly the squared norm of the original cotangent transition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology WP.Geometry.SectionConormal Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}

variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable {R : P.Pairs} {i j : Index Y} {x y : Model d}
    (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (P j).coordinates.domain)
    (a : P.curve i x ⟶ P.curve j y)

theorem scalar_comp {l : Index Y} {z : Model d}
    (b : P.curve j y ⟶ P.curve l z) (k : Fin n) :
    scalarOf (P := P) (i := i) (j := l) (x := x) (y := z) (a ≫ b) k =
      scalarOf a k * scalarOf b k := by
  unfold scalarOf
  rw [← map_mul, ← Units.val_mul]
  apply congrArg (fun t => complexPointEval (𝟙 ground) (Units.val t))
  rw [transition_induced, transition_induced, transition_induced, ← unitIsoCoefficient_comp]
  apply congrArg unitIsoCoefficient
  apply Iso.ext
  rw [← cotangent_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc (obj := (ground).Modules),
    Iso.inv_hom_id_assoc]

def precompose (u : Cutoff P) :
    P.Sheets j u.target y u.support ≃ P.Sheets i u.target x u.support where
  toFun t := ⟨t.1, a ≫ t.2⟩
  invFun t := ⟨t.1, inv a ≫ t.2⟩
  left_inv t := by simp
  right_inv t := by simp

theorem trace_sheets (R : P.Pairs) (u : Cutoff P) (k : Fin n)
    (hx : x ∈ (P i).coordinates.domain) :
    metricTrace R u i k x = ∑ᶠ t : P.Sheets i u.target x u.support,
      u.weight t.1.val * Complex.normSq (scalarOf (P := P) t.2 k) := by
  unfold metricTrace trace
  symm
  apply finsum_eq_of_bijective (sheetEquiv R hx u.inside) (Equiv.bijective _)
  intro t
  rw [contribution, sheet_scalar]
  rfl

include hx hy in
theorem trace_equivariant (R : P.Pairs) (u : Cutoff P) (k : Fin n) :
    metricTrace R u i k x =
      Complex.normSq (scalarOf a k) * metricTrace R u j k y := by
  rw [trace_sheets R u k hx, trace_sheets R u k hy, mul_finsum]
  symm
  apply finsum_eq_of_bijective (precompose a u) (Equiv.bijective _)
  intro t
  change _ = u.weight t.1.val * Complex.normSq (scalarOf (P := P) (i := i)
    (j := u.target) (x := x) (y := t.1.val) (a ≫ t.2) k)
  rw [scalar_comp, map_mul]
  ring

variable [∀ i, LocallyOfFiniteType (Y i).ground]

theorem trace_compatible (u : Cutoff P) (k : Fin n) (b : Arrow R)
    (hz : x ∈ (diagram R).overlap b) :
    metricTrace R u b.i k x = Complex.normSq ((line R k).changeFrame b x) *
      metricTrace R u b.j k ((diagram R).arrow b x) := by
  have hl := b.branch.left x hz
  have hr := b.branch.right x hz
  have h₁ := b.branch.source hz
  have h₂ := b.branch.target (b.branch.change.map_source hz)
  obtain ⟨e, he⟩ := exists_iso_of_point h₁ h₂ hl hr
  have h : (line R k).changeFrame b x = factor R b.i b.j k (b.branch.point x) :=
    (marked R).changeFrame_eq k (frames R k) b hz
  rw [h, factor_point h₁ h₂ e he k]
  exact trace_equivariant h₁ h₂ e R u k

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
