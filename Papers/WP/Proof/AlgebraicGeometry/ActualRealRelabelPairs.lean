import Papers.WP.Proof.AlgebraicGeometry.ActualRealRelabelAtlas

/-! The two copies keep the original comparison schemes on each side.
Mixed comparisons represent the full marked isomorphism sheaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Relabel

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}



variable (σ : Equiv.Perm (Fin n)) {P : Pieces Y d} (R : P.Pairs)
    (h : StableMarkedFamilyOver.chartAtlas Y) (hr : 2 < 2 * g + n)

def same (b : Bool) (i j : Index Y) :
    (charts σ P).Pair (index σ b i) (index σ b j) where
  W := (R i j).W
  affine := (R i j).affine
  span := span (labels σ b) (R i j).span
  universal := universal (labels σ b) (R i j).span (R i j).universal
  finite := (R i j).finite
  left := (R i j).left
  right := (R i j).right

def both : ∀ (b c : Bool) (i j : Index Y),
    (charts σ P).Pair (index σ b i) (index σ c j)
  | false, false, i, j => same σ R false i j
  | true, true, i, j => same σ R true i j
  | false, true, i, j =>
    ((charts σ P).exists_pair (atlas σ h) hr (index σ false i) (index σ true j)).some
  | true, false, i, j =>
    ((charts σ P).exists_pair (atlas σ h) hr (index σ true i) (index σ false j)).some

def pairs : (charts σ P).Pairs := fun i j =>
  both σ R h hr i.1.1 j.1.1 (forget σ i) (forget σ j)

def arrow (b : Bool) (a : Pieces.Arrow R) : Pieces.Arrow (pairs σ R h hr) := by
  cases b
  · exact ⟨index σ false a.i, index σ false a.j, a.x, a.y, a.w, a.hx, a.hy, a.left, a.right⟩
  · exact ⟨index σ true a.i, index σ true a.j, a.x, a.y, a.w, a.hx, a.hy, a.left, a.right⟩

def inclusion (b : Bool) :
    OpenSmoothChartMap (Pieces.realDiagram R) (Pieces.realDiagram (pairs σ R h hr)) where
  onIndex := index σ b
  onArrow := arrow σ R h hr b
  onChart _ := id
  mapsChart _ _ hz := hz
  smooth _ := contDiffOn_id
  source_eq _ := by cases b <;> rfl
  target_eq _ := by cases b <;> rfl
  mapsOverlap _ _ hx := by cases b <;> exact hx
  commutes _ _ _ := by cases b <;> rfl

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Relabel
