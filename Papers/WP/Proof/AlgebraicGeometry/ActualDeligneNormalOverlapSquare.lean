import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalOverlapIso

/-! The contracted comparison and the two landing identifications agree on stable fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable Retained.Valuation
open ComplexEtale ComplexEtale.Forget Pieces Clutch.Contract
open Filter
open scoped _root_.Topology
local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Normal
variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}

variable {i j : Index Z} (F : Projection H Q P) {S : Q.Pairs} {R : P.Pairs}
    {a : Arrow S} {z : Model e} (hz : z ∈ (diagram S).overlap a)
    (G : F.ComparisonGerm R a z)

set_option quotPrecheck false
local notation "z₁" => a.branch.change z
local notation "A" => Q.curve a.i z
local notation "B" => Q.curve a.j z₁
local notation "p" => F.onChart a.i z
local notation "q" => F.onChart a.j z₁
local notation "D" => P.curve (F.onIndex a.i) p
local notation "E" => P.curve (F.onIndex a.j) q
local notation "U" => (Q a.i).coordinates.point z
local notation "V" => (Q a.j).coordinates.point z₁
local notation "u" => (P (F.onIndex a.i)).coordinates.point p
local notation "v" => (P (F.onIndex a.j)).coordinates.point q
local notation "L" => (F a.i).chart.span
local notation "M" => (F a.j).chart.span
local notation "c" => (F a.i).point z
local notation "d₀" => (F a.j).point z₁
local notation "C" => (S a.i a.j).span
local notation "N" => (F.pair R a).span
local notation "t" => G.route.path z
local notation "π₀" => (A).prestable.projection
set_option maxHeartbeats 2200000 in
-- Use the common comparison curve and its two Cartesian projections.
theorem overlap_square
    {h : HasFiniteGeometricAutomorphisms (Relative.retained A 0)}
    {k : HasFiniteGeometricAutomorphisms (Relative.retained B 0)}
    (l : D ≅ kept A 0 h) (r : E ≅ kept B 0 k)
    (hl : Through (dropAt H Q a.i) L c U u l)
    (hr : Through (dropAt H Q a.j) M d₀ V v r)
    (α : A ⟶ B) (β : D ⟶ E)
    (hα : (Q.comparisonOfIso (a.branch.source hz)
      (a.branch.target (a.branch.change.map_source hz)) α).Factors C (a.branch.point z))
    (hβ : (P.comparisonOfIso G.source G.target β).Factors N (t ≫ G.v)) :
    l ≪≫ oldIso 0 h k (asFamilyIso α) = asFamilyIso β ≪≫ r := by
  obtain ⟨i₁,hi₁,hl₁,hr₁⟩ := hl
  obtain ⟨i₂,hi₂,hl₂,hr₂⟩ := hr
  obtain ⟨_,_,i₃,hi₃,hl₃,hr₃⟩ := hα
  obtain ⟨_,_,i₄,hi₄,hl₄,hr₄⟩ := hβ
  let J := Projection.changed (H := H) S a.i a.j
  have ha : α.iso.hom ≫ (B).prestable.projection = π₀ := α.hom_over
  have hb : l.inv.iso.hom ≫ (D).prestable.projection = π₀ := l.inv.hom_over
  have h₁ : i₁ ≫ (L).projection = (π₀ ≫ t) ≫ G.route.v := by
    rw [Category.assoc,G.route.second.self_of_nhds]
    exact hi₁
  have h₂ : (α.iso.hom ≫ i₂) ≫ (M).projection = (π₀ ≫ t) ≫ G.route.w := by
    rw [Category.assoc,hi₂,← Category.assoc]
    exact (congrArg (· ≫ d₀) ha).trans (by rw [Category.assoc,G.route.third.self_of_nhds]; rfl)
  have h₃ : (i₃ ≫ J.c) ≫ J.span.projection = (π₀ ≫ t) ≫ G.route.u := by
    rw [Category.assoc,J.projection,hi₃,Category.assoc,G.route.first.self_of_nhds]
    rfl
  have h₄ : (l.inv.iso.hom ≫ i₄) ≫ (N).projection = (π₀ ≫ t) ≫ G.v := by
    rw [Category.assoc,hi₄,← Category.assoc]
    exact (congrArg (· ≫ t ≫ G.v) hb).trans (Category.assoc _ _ _).symm
  have e₁ : i₁ ≫ (L).toLeft = (i₃ ≫ J.c) ≫ J.span.toLeft := by
    rw [Category.assoc,J.first,← Category.assoc,hl₃]
    exact hl₁
  have e₂ : (α.iso.hom ≫ i₂) ≫ (M).toLeft = (i₃ ≫ J.c) ≫ J.span.toRight := by
    rw [Category.assoc,hl₂,Category.assoc i₃,J.second,← Category.assoc i₃,hr₃]
    change _ = (α.iso.hom ≫ _) ≫ _
    rw [Category.assoc]
    rfl
  have e₃ : i₁ ≫ (L).toRight = (l.inv.iso.hom ≫ i₄) ≫ (N).toLeft := by
    rw [Category.assoc,hl₄]
    exact hr₁
  have he := joined_right G.route.chart G.factors (π₀ ≫ t) _ _ _ _ h₁ h₂ h₃ h₄ e₁ e₂ e₃
  apply old_square α β l r
  apply pullback.hom_ext
  · rw [Category.assoc,hr₂,Category.assoc l.inv.iso.hom,hr₄] at he
    rw [Category.assoc,Category.assoc]
    exact he
  · exact (Category.assoc _ _ _).trans ((congrArg (α.iso.hom ≫ ·) r.inv.hom_over).trans
      (ha.trans (hb.symm.trans ((congrArg (l.inv.iso.hom ≫ ·) β.hom_over.symm).trans
        (Category.assoc _ _ _).symm))))

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
