import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeChart

/-! A canonical differential on a smooth integral curve and its local expressions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SignedDegree

open Module LinearMap

open WP.AlgebraicGeometry.AffineH1 Opposite

variable {K : Type} [Field K] {X : Scheme.{0}} {m : ℕ}
    {F G : TopCat.Sheaf (ModuleCat.{0} K) X} {V : X.Opens} {U : Fin m → X.Opens}

open WP.Geometry WP.Geometry.ModuleHomSheaf WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1

variable [X.IsSeparated] {g : ℕ} {q : X ⟶ Spec (CommRingCat.of K)}
    (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)

/-- Expression of the distinguished generator on one omitted point chart. -/
structure Expansion (j x : X) extends Parameter q (A j).originalOpen x where
  localFrame : W ≤ (A x).originalOpen
  a : ℕ
  b : ℕ
  u : Γ(X, W)ˣ
  formula : coefficient A (inf_le_left.trans localFrame)
      (inf_le_right : W ⊓ (A j).originalOpen ≤ _) * restrict inf_le_left t ^ a =
        restrict inf_le_left ((u : Γ(X, W)) * t ^ b)

namespace Expansion

variable {A} {j x : X} (E : Expansion A j x)

def order : ℤ := (E.b : ℤ) - E.a

def present [IsIntegral X] :
    ((frame A j).symm).Presentation E.W E.order := by
  let _ : Nonempty E.W := ⟨x,E.mem⟩
  exact principal A j E.localFrame E.t
    (times_parameter q E.s E.base E.inside E.t E.prime.ne_zero E.kernel)
    E.a E.b E.u E.formula

theorem exists_at [IsAlgClosed K] [IsIntegral X] [IsProper q] (hn : AtWorstNodal q)
    (hs : ∀ z, SmoothAt q z) (hx : x ∉ (A j).originalOpen) :
    Nonempty (Expansion A j x) := by
  obtain ⟨P,h⟩ := exists_parameter hn hs ⟨j,(A j).originalOpen_mem⟩ hx (A x).originalOpen_mem
  let _ : Nonempty P.W := ⟨x,P.mem⟩
  obtain ⟨a,b,u,hu⟩ := chart_unit P.affine P.prime P.complement
    (coefficient_unit A (inf_le_left.trans h) inf_le_right)
  exact ⟨P,h,a,b,u,hu⟩

end Expansion

/-- Index all points where the chosen frame may have a zero or pole.
This set is allowed to contain points with zero order. -/
structure Differential (j : X) where
  size : ℕ
  point : Fin size ≃ ↥((↑(A j).originalOpen : Set X)ᶜ)
  localExpression : ∀ i, Expansion A j (point i).val

namespace Differential

variable {A} {j : X}

theorem exists_of_smooth [IsAlgClosed K] [IsIntegral X] [IsProper q] (hn : AtWorstNodal q)
    (hs : ∀ z, SmoothAt q z) : Nonempty (Differential A j) := by
  classical
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let _ : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let _ : IsNoetherian X := ⟨⟩
  let T := ((↑(A j).originalOpen : Set X)ᶜ)
  let _ : Finite ↥T := (outside hn (V := (A j).originalOpen)
    ⟨j,(A j).originalOpen_mem⟩).1.to_subtype
  let _ : Fintype ↥T := Fintype.ofFinite _
  let e := (Fintype.equivFin ↥T).symm
  exact ⟨Fintype.card ↥T, e,
    fun i => (Expansion.exists_at hn hs (x := (e i).val) (A := A) (j := j)
      (e i).property).some⟩

end Differential

end WP.AlgebraicGeometry.MarkedCurves.SignedDegree
