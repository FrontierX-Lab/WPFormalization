import Papers.WP.Proof.AlgebraicGeometry.ActualContractedComponentUnstable
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurveAffineCoverContainingComplement
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFreshParameterDimension

/-! Two prescribed smooth closed points have one common smooth affine neighbourhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K

private theorem basic_add {U : X.Opens} (f g : Γ(X, U))
    {x : X} (hx : x ∈ X.basicOpen f) (hx' : x ∉ X.basicOpen g) :
    x ∈ X.basicOpen (f + g) := by
  have he : X.basicOpen (-g) = X.basicOpen g := by
    rw [← X.basicOpen_pow (-g) (show 0 < 2 by decide),neg_sq,
      X.basicOpen_pow g (show 0 < 2 by decide)]
  have h := X.basicOpen_add_le (f + g) (-g)
  rw [add_neg_cancel_right,he] at h
  exact (show x ∈ X.basicOpen (f + g) ∨ x ∈ X.basicOpen g from h hx).resolve_right hx'

theorem affine_inside {U V : X.Opens} (hu : IsAffineOpen U) {x y : X}
    (hx : x ∈ U) (hy : y ∈ U) (hx' : x ∈ V) (hy' : y ∈ V) :
    ∃ W : X.Opens, IsAffineOpen W ∧ W ≤ V ∧ x ∈ W ∧ y ∈ W := by
  obtain ⟨f,hf,hfx⟩ := hu.exists_basicOpen_le (V := V) ⟨x,hx'⟩ hx
  obtain ⟨g,hg,hgy⟩ := hu.exists_basicOpen_le (V := V) ⟨y,hy'⟩ hy
  by_cases hfy : y ∈ X.basicOpen f
  · exact ⟨_,hu.basicOpen f,hf,hfx,hfy⟩
  by_cases hgx : x ∈ X.basicOpen g
  · exact ⟨_,hu.basicOpen g,hg,hgx,hgy⟩
  refine ⟨_,hu.basicOpen (f + g),(X.basicOpen_add_le f g).trans (sup_le hf hg),
    basic_add f g hfx hgx,?_⟩
  rw [add_comm]
  exact basic_add g f hgy hfy

variable [IsAlgClosed K] [IsNoetherian X] [IsReduced X]

theorem neighbourhood (p : X ⟶ k) (h : PrestableFieldFibre p g)
    {x y : X} (hx : IsClosed ({x} : Set X)) (hy : IsClosed ({y} : Set X))
    {V : X.Opens} (hv : x ∈ V) (hw : y ∈ V) :
    ∃ W : X.Opens, IsAffineOpen W ∧ W ≤ V ∧ x ∈ W ∧ y ∈ W := by
  let G : X.Opens := ⟨({x} ∪ {y} : Set X)ᶜ,(hx.union hy).isOpen_compl⟩
  have hg (A : Set X) (hA : A ∈ irreducibleComponents X) : hA.1.genericPoint ∈ G := by
    let z := genericPoints.ofComponent (α := X) ⟨A,hA⟩
    exact not_or.mpr ⟨actualNodalGenericPoints_avoid_closed p h.nodal x hx z,
      actualNodalGenericPoints_avoid_closed p h.nodal y hy z⟩
  obtain ⟨U,hu,hc⟩ := exists_actualNodalCurve_affineOpen_covering_complement p h G hg
  have he (a : X) (ha : a ∈ ({x} ∪ {y} : Set X)) : a ∈ U := by
    have h' : a ∈ U ⊔ G := hc.symm ▸ (show a ∈ (⊤ : X.Opens) from trivial)
    exact (show a ∈ U ∨ a ∈ G from h').resolve_right (fun hn => hn ha)
  exact affine_inside hu (he x (Or.inl rfl)) (he y (Or.inr rfl)) hv hw

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
