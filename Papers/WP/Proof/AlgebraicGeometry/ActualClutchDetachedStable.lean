import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDetachedAutomorphisms

/-! Detaching a pointed elliptic tail gives a stable family over the same base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open WP.Geometry.NodeIntersection WP.Geometry.NodeBranchFinite

local notation:max "pt " R:max => Spec (CommRingCat.of R)


open SepTree.Cutting

theorem stability {S : Scheme.{0}} {g n : ℕ} (A : PointedPrestableFamily S g (n + 1))
    (E : PointedPrestableFamily S 1 1) (D : StableMarkedCurveFamily S (g + 1) n)
    (i : A.curve ⟶ D.prestable.curve) (j : E.curve ⟶ D.prestable.curve)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ D.prestable.projection = A.projection)
    (hj : j ≫ D.prestable.projection = E.projection)
    (h : IsPullback (A.marks (Fin.last n)) (E.marks 0) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (hb : ∀ t : Fin n, A.marks t.castSucc ≫ i = D.prestable.marks t) :
    HasFiniteGeometricAutomorphisms A := by
  intro K _ _ y
  let _ : IsReduced (pullback D.prestable.projection y) :=
    actualPointedPrestableGeometricFibre_isReduced D.prestable y
  obtain ⟨_,_,hs,hs'⟩ := fibre_cover A E i j hi hj h hc y
  apply finite (fibreMap_snd y i hi) (pushout_of_cover hs hs') _ (D.stable K y)
  intro t
  apply pullback.hom_ext
  · rw [Category.assoc,fibreMap_fst,first_projection_assoc,first_projection,hb]
  rw [Category.assoc,fibreMap_snd,second_projection,second_projection]

variable {S X : Scheme.{0}} {g n : ℕ}
    (s : S ⟶ pt ℂ) (E : StableMarkedCurveFamily S 1 1)
    (D : StableMarkedCurveFamily S (g + 1) n)
    {p : X ⟶ S} {a : S ⟶ X} {i : X ⟶ D.prestable.curve}
    {j : E.prestable.curve ⟶ D.prestable.curve}
    [IsClosedImmersion i] [IsClosedImmersion j]
    [IsReduced D.prestable.curve] [LocallyOfFinitePresentation i]
    (hg : 0 < g)
    (ha : a ≫ p = 𝟙 _) (hi : i ≫ D.prestable.projection = p)
    (hj : j ≫ D.prestable.projection = E.prestable.projection)
    (h : IsPullback a (E.prestable.marks 0) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (b : Fin n → (S ⟶ X)) (hb : ∀ t, b t ≫ i = D.prestable.marks t)

def stable : StableMarkedCurveFamily S g (n + 1) where
  prestable := prestable s E D hg ha hi hj h hc b hb
  stable := by
    let w : Fin (n + 1) → (S ⟶ X) := Fin.snoc b a
    apply stability _ E.prestable D i j hi hj _ hc
    · intro t
      change w t.castSucc ≫ i = _
      unfold w
      rw [Fin.snoc_castSucc,hb]
    · change IsPullback (w (Fin.last n)) (E.prestable.marks 0) i j
      unfold w
      rw [Fin.snoc_last]
      exact h

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach
